/* Invocation-local transport for the unchanged Isabelle/LLVM solver.
 * The driver supplies its ABI declarations and callbacks, not its CLI main.
 * This transport and parser are outside the HOL proof boundary.
 */
#define main isasat_original_main
#include "isasat_driver.c"
#undef main
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif

static void worker_error(const char *message) {
  fprintf(stderr, "IsaSAT worker: %s\n", message);
  exit(2);
}

/* A bounded token reader avoids scanf integer overflow and unbounded frames. */
static int token(char text[32]) {
  int c;
  do { c = getchar(); } while (c != EOF && isspace((unsigned char)c));
  if (c == EOF) return 0;
  size_t n = 0;
  do {
    if (n == 31) worker_error("oversized token");
    text[n++] = (char)c;
    c = getchar();
  } while (c != EOF && !isspace((unsigned char)c));
  text[n] = 0;
  return 1;
}

static int64_t number(void) {
  char text[32], *end;
  if (!token(text)) worker_error("truncated request");
  const char *digit = text + (text[0] == '-');
  if (!*digit) worker_error("invalid integer");
  for (const char *p = digit; *p; ++p)
    if (*p < '0' || *p > '9') worker_error("invalid integer");
  errno = 0;
  long long n = strtoll(text, &end, 10);
  if (errno || *end) worker_error("integer out of range");
  return (int64_t)n;
}

static int solve(int64_t variables, int64_t count) {
  CLAUSES clauses = new_clauses(count);
  if (!clauses.clauses) worker_error("out of memory");
  int has_empty = 0;
  uint64_t hint = 5 * (uint64_t)count;
  for (int64_t i = 0; i < count; ++i) {
    CLAUSE cl = new_clause();
    int64_t literal;
    while ((literal = number()) != 0) {
      if (literal < -variables || literal > variables)
        worker_error("literal outside declared vocabulary");
      if (cl.used >= INT32_MAX) worker_error("clause too long");
      append_lit((int32_t)literal, &cl);
    }
    has_empty |= cl.used == 0;
    hint += (uint64_t)cl.used;
    /* Match upstream's parser representation: LLVM consumes a tight input
       array, not the growable C parser buffer's capacity. */
    clauses.clauses[i] = cl.used ? copy_clause(&cl) : (CLAUSE){0};
    free_clause(&cl);
  }
  /* The generated input convention and the old adapter use these shortcuts. */
  if (!count || has_empty) {
    /* new_clauses reserves an extra uninitialized slot; only count entries
       belong to the input. Upstream free_clauses iterates one slot too far. */
    for (int64_t i = 0; i < count; ++i) free_clause(&clauses.clauses[i]);
    free(clauses.clauses);
    return has_empty ? 20 : 10;
  }
  model = (MODEL){ .model = malloc(((size_t)variables + 2) * sizeof(int32_t)),
                   .used = 0, .size = (int)variables + 2 };
  if (!model.model) worker_error("out of memory");
  /* Profiling is disabled for this service; no model/proof output on stdout. */
  proof = NULL;
  proof_clause = NULL;
  int64_t result = IsaSAT_LLVM_IsaSAT_wrapped(hint, 1, 1, 1, 10, 17, 4,
                                           1, 141733, 429496729, 1000, 1, 300, 3,
                                           clauses);
  /* The generated entry point consumes clauses and frees its solver state. */
  free(model.model);
  model = (MODEL){0};
  if (result < 0 || result > 3) worker_error("invalid native result");
  return (result & 2) ? 0 : (result & 1) ? 20 : 10;
}

int main(int argc, char **argv) {
  if (argc != 1 && argc != 3) worker_error("usage: isasat-worker [--parent-pid PID]");
#ifdef __linux__
  /* Also stop during a solve if the owning engine is killed abruptly. */
  if (prctl(PR_SET_PDEATHSIG, SIGKILL) != 0) worker_error("parent guard failed");
#endif
  if (argc == 3) {
    char *end;
    errno = 0;
    long parent = strtol(argv[2], &end, 10);
    if (strcmp(argv[1], "--parent-pid") || errno || *end || parent <= 0 ||
        (long)getppid() != parent) worker_error("owner no longer present");
  }
  puts("IOL-ISASAT 1");
  if (fflush(stdout)) worker_error("handshake write failed");
  char command[32];
  int64_t previous = 0;
  while (token(command)) {
    if (!strcmp(command, "QUIT")) {
      puts("BYE");
      return fflush(stdout) ? 2 : 0;
    }
    if (strcmp(command, "SOLVE")) worker_error("unknown command");
    int64_t id = number(), variables = number(), clauses = number();
    if (id <= previous || variables < 0 || variables > INT32_MAX - 2 ||
        clauses < 0 || clauses > INT32_MAX) worker_error("invalid request bounds or id");
    previous = id;
    int result = solve(variables, clauses);
    printf("RESULT %lld %d\n", (long long)id, result);
    if (fflush(stdout)) worker_error("response write failed");
  }
  if (ferror(stdin)) worker_error("request read failed");
  return 0; /* Closing the owner's pipe is also a shutdown request. */
}
