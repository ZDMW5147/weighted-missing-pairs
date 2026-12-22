"""Restore the original Lean source, leaving any existing local edits alone."""

from hashlib import sha256
from pathlib import Path
import lzma


EXPECTED = "1764dff55dfce52fc68b7e9675b4e97074ef23a977be614acaec1a35ae494fec"
SIZE = 13_173_864


def main():
    path = Path(__file__).resolve().with_name("SixGrid.lean")
    with lzma.open(path.with_suffix(".lean.xz"), "rb") as stream:
        data = stream.read(SIZE + 1)
    if len(data) != SIZE or sha256(data).hexdigest() != EXPECTED:
        raise ValueError("Unexpected SixGrid.lean contents")
    if path.exists():
        if path.read_bytes() != data:
            raise FileExistsError("Existing SixGrid.lean differs. No changes made.")
    else:
        with path.open("xb") as out:
            out.write(data)
    print(path.name, len(data), "bytes, SHA-256", EXPECTED)


if __name__ == "__main__":
    main()
