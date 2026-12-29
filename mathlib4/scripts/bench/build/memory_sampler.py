#!/usr/bin/env python3
"""
Samples the anonymous memory in use by the processes of this process's control group while a
build runs and reports its peak above the value at the start, as the metric `build//peak-anon`.

The largest resident size of a single process (`build//maxrss`) does not say how much memory a
build needs in total, and it means little for long-lived build workers (lean4#17644). This metric
is the sum over all processes.

It reads `Anonymous` minus `LazyFree` from `/proc/<pid>/smaps_rollup`. `LazyFree` is memory that a
process gave up with `MADV_FREE` and did not write to again: the kernel takes it when it needs
memory, but it still counts as resident. The counters of the control group cannot be used for
this: they keep counting a page as given up after the process wrote to it again, until the
kernel next scans the page.

Reading `smaps_rollup` walks the page tables of a process, which takes milliseconds for a process
with many mappings. The sampler therefore waits between two sweeps at least five times as long as
the last sweep took, and at least one second.

The peak depends on which build steps overlap, so it varies more between runs than `maxrss`.
The control group may contain other processes; their memory at the start is subtracted.

usage: memory_sampler.py <output file> <stop file>
Samples until the stop file exists or the calling script is gone.
"""

import json
import os
import sys
import time
from pathlib import Path

MIN_INTERVAL = 1.0


def procs_file() -> Path | None:
    # cgroup v2: a single line `0::<path>`
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if line.startswith("0::"):
            path = Path("/sys/fs/cgroup") / line[3:].lstrip("/") / "cgroup.procs"
            if path.exists():
                return path
    return None


def in_use(path: Path) -> int:
    total = 0
    for pid in path.read_text().split():
        try:
            rollup = Path(f"/proc/{pid}/smaps_rollup").read_text()
        except OSError:
            continue  # the process is gone, or it is a kernel thread
        anon = lazy = 0
        pss = None
        for line in rollup.splitlines():
            if line.startswith("Anonymous:"):
                anon = int(line.split()[1])
            elif line.startswith("Pss_Anon:"):
                pss = int(line.split()[1])
            elif line.startswith("LazyFree:"):
                lazy = int(line.split()[1])
        # `Pss_Anon` counts a page that several processes share once in total, such as the pages
        # that workers forked from one template have in common
        total += max((anon if pss is None else pss) - lazy, 0) * 1024
    return total


def main() -> None:
    output, stop = Path(sys.argv[1]), Path(sys.argv[2])
    parent = os.getppid()
    path = procs_file()
    if path is None:
        return
    start = in_use(path)
    peak = start
    sweeps = 0
    slowest = 0.0
    while not stop.exists():
        if os.getppid() != parent:
            return  # the build script died; report nothing
        t0 = time.monotonic()
        peak = max(peak, in_use(path))
        took = time.monotonic() - t0
        sweeps += 1
        slowest = max(slowest, took)
        time.sleep(max(MIN_INTERVAL, 5 * took))
    with open(output, "a") as f:
        f.write(json.dumps({"metric": "build//peak-anon", "value": peak - start, "unit": "B"}) + "\n")
    print(f"memory sampler: {sweeps} sweeps, slowest {slowest * 1000:.0f} ms", file=sys.stderr)


if __name__ == "__main__":
    main()
