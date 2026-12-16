"""Run with Python 3. No third-party modules required."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent.parent
def source(name):
    return (root / name).read_text(encoding="utf-8")

for line in source("SHA256SUMS").splitlines():
    digest, name = line.split("  ", 1)
    assert sha256((root / name).read_bytes()).hexdigest() == digest, name
cfg = json.loads(source("comparator.json"))
names = cfg["theorem_names"]
assert len(names) == 6
for kind in ["Challenge", "Solution"]:
    src = source(kind + ".lean")
    assert ["PadovanStability." + n for n in re.findall(r"^theorem (\w+)", src, re.M)] == names
    assert len(re.findall(r"\bsorry\b", src)) == (6 if kind == "Challenge" else 0)
def signatures(filename):
    return [re.sub(r"\s+", " ", m) for m in
            re.findall(r"^theorem .*? := by", source(filename), re.M | re.S)]
assert signatures("Challenge.lean") == signatures("Solution.lean")
print("Checksums and six statement signatures agree.")

# a = 1/sqrt(r) satisfies a^6 + a^4 = 1. Use rational enclosures.
def p(t):
    return t**6 + t**4 - 1
l, u = F(0), F(1)
for _ in range(100):
    x = (l+u)/2
    if p(x) < 0:
        l = x
    else:
        u = x
assert p(l) < 0 < p(u)
assert 1/l**4 < 2 < 1/u**6
# H=2 is on level 2. The continuous sufficient bound lies below 0.048.
e = F(48,1000)
assert (1-l)**2 < 8 * e**2
assert (1-u)*l**2/2 > e > (1-l)*u**3/2
for k in [0, 1, 2, 3, 6, 9]:
    print(f"k={k:2d}  lower endpoint={float(l**(-2*k)):.9f}  margin={float((1-l)*l**k/2):.9f}")
# At width r^3 and epsilon = 0.05 the first possible strict failure
# from zero is at tick 14. This is a separate arithmetic illustration.
def reach(a,n):
    return sum(a**j for j in range(n))/20
assert reach(u,13) < l**3/2 and reach(l,14) > u**3/2
print("Window 2, level change at r^3 and the tick-14 example passed.")

# Extra finite checks of the factor construction. No role in the Lean proof.
sub = dict(a="b", b="c", c="ab")
words = ["a"]
for _ in range(30):
    words.append("".join(sub[c] for c in words[-1]))
for k in range(25):
    assert words[k] in words[3*(k//3+2)]
print("All 25 sample factors occur by the stated stage.")
