/* Test-only linker wrappers: catch leaked, invalidly freed and boundary-
 * overwritten allocations across a long worker session. Not a sanitizer. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *__real_malloc(size_t);
void __real_free(void *);
typedef struct Block { void *base, *user; size_t size; struct Block *next; } Block;
static Block *blocks;
#define GUARD 32

static void validate(Block *b) {
  unsigned char *base = b->base;
  for (size_t i=0; i<GUARD; ++i) {
    assert(base[i] == 0xa5);
    assert(base[GUARD+b->size+i] == 0xa5);
  }
}
void *__wrap_malloc(size_t size) {
  if (size > SIZE_MAX-2*GUARD) return NULL;
  unsigned char *base = __real_malloc(size+2*GUARD);
  Block *b = __real_malloc(sizeof *b);
  assert(base && b);
  memset(base,0xa5,GUARD);
  memset(base+GUARD+size,0xa5,GUARD);
  *b = (Block){base,base+GUARD,size,blocks}; blocks=b;
  return b->user;
}
void *__wrap_calloc(size_t n, size_t size) {
  if (size && n > SIZE_MAX/size) return NULL;
  void *p = __wrap_malloc(n*size);
  if (p) memset(p,0,n*size);
  return p;
}
void __wrap_free(void *p) {
  if (!p) return;
  Block **link=&blocks;
  while (*link && (*link)->user!=p) link=&(*link)->next;
  assert(*link && "invalid or double free");
  Block *b=*link; validate(b); *link=b->next;
  __real_free(b->base); __real_free(b);
}
void *__wrap_realloc(void *p, size_t size) {
  if (!p) return __wrap_malloc(size);
  Block *b=blocks;
  while (b && b->user!=p) b=b->next;
  assert(b && "invalid realloc"); validate(b);
  void *q=__wrap_malloc(size);
  if (!q) return NULL;
  memcpy(q,p,size<b->size ? size : b->size);
  __wrap_free(p);
  return q;
}
__attribute__((destructor)) static void allocation_exit(void) {
  if (blocks) {
    size_t count=0, bytes=0;
    for (Block *b=blocks;b;b=b->next) { validate(b);++count;bytes+=b->size; }
    fprintf(stderr,"worker allocation guard: %zu leaks (%zu bytes)\n",count,bytes);
    abort();
  }
}
