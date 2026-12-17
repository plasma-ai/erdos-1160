"""Compare the finite simple-group inputs with Breuer's GAP catalogue."""

import argparse
from collections import Counter
from hashlib import sha256
from math import factorial, prod
from urllib.request import urlopen
import xml.etree.ElementTree as ET

from assets.simple_orders import simple_orders


SOURCE = "https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html"
TABLE_SHA256 = "1d25a5b184ef3298473ca3a53802abcdfac49ae213cb98bdf880a3c333f48aa1"


def outer_order(cell):
    notation = cell.text or ""
    for part in cell:
        tag = part.tag.split("}")[-1]
        notation += {"sup": "^", "sub": "_"}[tag] + part.text + (part.tail or "")
    factors = []
    for term in notation.split(" × "):
        if term.startswith("D_"):
            factors.append(int(term[2:]))
        elif term.startswith("S_"):
            factors.append(factorial(int(term[2:])))
        elif "^" in term:
            base, power = map(int, term.split("^"))
            factors.append(base ** power)
        else:
            factors.append(int(term))
    return prod(factors)


def catalogue(payload, limit=2 ** 27):
    root = ET.fromstring(payload.replace(b"&times;", b"&#215;").replace(b"&nbsp;", b"&#160;"))
    types = []
    for row in root.findall(".//{*}tr"):
        cells = row.findall("{*}td")
        if cells:
            order = int(cells[2].text)
            if order < limit:
                types.append((order, outer_order(cells[5])))
    return types


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-upstream", action="store_true",
                        help="compare the generated table with Breuer's online catalogue")
    args = parser.parse_args()
    types = simple_orders()
    encoded = "".join(f"{order}\t{outer}\n" for order, outer in types).encode()
    if sha256(encoded).hexdigest() != TABLE_SHA256:
        raise ValueError("The generated simple-group orders differ from the checked catalogue.")
    if args.check_upstream:
        with urlopen(SOURCE, timeout=30) as response:
            payload = response.read()
        print("GAP catalogue sha256", sha256(payload).hexdigest())
        if Counter(catalogue(payload, 2 ** 29)) != Counter(types):
            raise ValueError("The generated simple-group types differ from the GAP catalogue.")
    print("Generated catalogue sha256", TABLE_SHA256)
    for m in range(16, 28):
        print(m, sum(order < 2**m for order, outer in types))


if __name__ == "__main__":
    main()
