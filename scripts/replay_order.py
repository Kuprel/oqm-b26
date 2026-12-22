"""List the full B26 import closure in dependency order and check for orphan files."""
from pathlib import Path
import re


def modules(root=Path(".")):
    seen = set()
    order = []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        source = (root / name.replace(".", "/")).with_suffix(".lean").read_text()
        for dep in re.findall(r"^import (B26\.\w+)", source, re.M):
            visit(dep)
        order.append(name)

    visit("B26")
    want = {"B26"} | {"B26." + path.stem for path in (root / "B26").glob("*.lean")}
    if seen != want:
        raise ValueError(f"Inconsistent module list {seen ^ want}")
    return order


if __name__ == "__main__":
    print(*modules())
