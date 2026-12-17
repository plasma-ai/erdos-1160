"""Prepare the two count columns from Max Horn's group-count compilation."""

import json
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen


SOURCE = "https://groups.quendi.de/gap/grps.json"
SOURCE_SHA256 = "cd157b85425957b049d896d9a834f037e0b2d9a478605b94cc70abd1b935ac78"
TABLE_SHA256 = "24f90d7a27db7da5f06a1c49f0b57b27a284096fcb3542f635ea3e617a21f438"
TABLE = Path(__file__).resolve().parents[2] / ".lake" / "horn_group_data.json"


def horn_counts():
    if not TABLE.exists():
        raise FileNotFoundError("Run python3 -B blueprint/assets/horn_counts.py from the project root.")
    payload = TABLE.read_bytes()
    if sha256(payload).hexdigest() != TABLE_SHA256:
        raise ValueError("The local group-count table differs from the checked extract.")
    return json.loads(payload)["data"]


if __name__ == "__main__":
    with urlopen(SOURCE, timeout=30) as response:
        source = response.read()
    if sha256(source).hexdigest() != SOURCE_SHA256:
        raise ValueError("Horn's source differs from the version used in the proof.")
    rows = [row[:2] for row in json.loads(source)["data"][:50000]]
    payload = (json.dumps({"data": rows}, separators=(",", ":")) + "\n").encode()
    if sha256(payload).hexdigest() != TABLE_SHA256:
        raise ValueError("The generated group-count table differs from the checked extract.")
    TABLE.parent.mkdir(exist_ok=True)
    TABLE.write_bytes(payload)
    print("Group counts sha256", TABLE_SHA256)
