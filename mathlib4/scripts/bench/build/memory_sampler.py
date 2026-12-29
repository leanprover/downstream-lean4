#!/usr/bin/env python3
"""
Samples the anonymous memory of this process's control group while a build runs and reports its
peak above the value at the start, as the metric `build//peak-anon`.

The largest resident size of a single process (`build//maxrss`) does not say how much memory a
build needs in total, and it means little for long-lived build workers (lean4#17644). This metric
is the sum over all processes. It reads the anonymous pages on the kernel's active and inactive
lists, which leaves out pages that a process gave up with `MADV_FREE`: the kernel takes those
when it needs memory, but they still count as resident.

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

INTERVAL = 0.1


def stat_file() -> Path | None:
    # cgroup v2: a single line `0::<path>`
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if line.startswith("0::"):
            path = Path("/sys/fs/cgroup") / line[3:].lstrip("/") / "memory.stat"
            if path.exists():
                return path
    return None


def anon(path: Path) -> int:
    total = 0
    for line in path.read_text().splitlines():
        key, _, value = line.partition(" ")
        if key in ("active_anon", "inactive_anon"):
            total += int(value)
    return total


def main() -> None:
    output, stop = Path(sys.argv[1]), Path(sys.argv[2])
    parent = os.getppid()
    path = stat_file()
    if path is None:
        return
    start = anon(path)
    peak = start
    while not stop.exists():
        if os.getppid() != parent:
            return  # the build script died; report nothing
        peak = max(peak, anon(path))
        time.sleep(INTERVAL)
    with open(output, "a") as f:
        f.write(json.dumps({"metric": "build//peak-anon", "value": peak - start, "unit": "B"}) + "\n")


if __name__ == "__main__":
    main()
