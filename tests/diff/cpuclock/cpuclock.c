/* The CPU time of a thread, read from another thread: tests/diff/Diff.lean's per-case budget
 * (`DiffTest.withCpuBudget`). A model call runs on its own thread; the runner reads that thread's
 * clock, so the budget counts the call's own CPU time, which a loaded host does not inflate the way
 * it inflates wall-clock time. Lean 4 passes and returns `UInt64` unboxed, and a `BaseIO` extern
 * takes no world argument.
 *
 * `air2lean_thread_handle` names the calling thread: its Mach port on macOS, its CPU clock id
 * elsewhere (POSIX `pthread_getcpuclockid`). `air2lean_thread_cpu_ns` reads that thread's user and
 * system time in nanoseconds, or returns UINT64_MAX when it cannot (an exited thread). */
#include <pthread.h>
#include <stdint.h>
#include <time.h>
#ifdef __APPLE__
#include <mach/mach.h>
#endif

uint64_t air2lean_thread_handle(void) {
#ifdef __APPLE__
  return (uint64_t)pthread_mach_thread_np(pthread_self());
#else
  clockid_t clock;
  return pthread_getcpuclockid(pthread_self(), &clock) == 0 ? (uint64_t)(int64_t)clock : UINT64_MAX;
#endif
}

uint64_t air2lean_thread_cpu_ns(uint64_t handle) {
#ifdef __APPLE__
  thread_basic_info_data_t info;
  mach_msg_type_number_t count = THREAD_BASIC_INFO_COUNT;
  if (thread_info((thread_act_t)handle, THREAD_BASIC_INFO, (thread_info_t)&info, &count) != KERN_SUCCESS)
    return UINT64_MAX;
  return ((uint64_t)info.user_time.seconds + (uint64_t)info.system_time.seconds) * 1000000000ull +
         ((uint64_t)info.user_time.microseconds + (uint64_t)info.system_time.microseconds) * 1000ull;
#else
  struct timespec now;
  if (handle == UINT64_MAX || clock_gettime((clockid_t)(int64_t)handle, &now) != 0) return UINT64_MAX;
  return (uint64_t)now.tv_sec * 1000000000ull + (uint64_t)now.tv_nsec;
#endif
}
