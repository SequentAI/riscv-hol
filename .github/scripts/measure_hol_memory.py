"""Measure the peak sampled RSS of a Linux build command and its descendants."""

import os
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path

_PROC = Path("/proc")


def _tree_rss_pages(root: int) -> int:
    children: dict[int, list[int]] = defaultdict(list)
    rss_pages: dict[int, int] = {}
    for process in _PROC.iterdir():
        if not process.name.isdecimal():
            continue
        try:
            stat = (process / "stat").read_bytes()
        except (FileNotFoundError, PermissionError, ProcessLookupError):
            continue
        # The process name can contain whitespace and parentheses.
        fields = stat.rsplit(b")", 1)[1].split()
        pid = int(process.name)
        children[int(fields[1])].append(pid)
        rss_pages[pid] = int(fields[21])

    total = 0
    pending = [root]
    while pending:
        pid = pending.pop()
        total += rss_pages.get(pid, 0)
        pending.extend(children[pid])
    return total


def main(command: list[str]) -> int:
    page_bytes = os.sysconf("SC_PAGE_SIZE")
    started = time.monotonic()
    peak_pages = 0
    with subprocess.Popen(command) as process:
        while True:
            peak_pages = max(peak_pages, _tree_rss_pages(process.pid))
            try:
                status = process.wait(timeout=0.1)
                break
            except subprocess.TimeoutExpired:
                continue

    peak_mib = peak_pages * page_bytes / (1024 * 1024)
    print(f"Peak sampled aggregate RSS: {peak_mib:.1f} MiB", flush=True)
    print(f"Command elapsed time: {time.monotonic() - started:.2f} s", flush=True)
    return 128 - status if status < 0 else status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
