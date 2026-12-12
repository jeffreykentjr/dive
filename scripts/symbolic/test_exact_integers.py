#!/usr/bin/env python3
"""Exact integers in the trace value form: bare up to 2**53, {"int": "<digits>"} beyond."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from engine import ENGINE_BITS, Unsupported, exact_integer, natural_divide, read_integer  # noqa: E402


def main():
    edge = 2**53
    cases = [
        (edge, "9007199254740992"),
        (-edge, "-9007199254740992"),
        (edge + 1, '{"int": "9007199254740993"}'),
        (-(edge + 1), '{"int": "-9007199254740993"}'),
        (2**63 - 1, '{"int": "9223372036854775807"}'),
        (-(2**63), '{"int": "-9223372036854775808"}'),
        (10**30, '{"int": "1000000000000000000000000000000"}'),
    ]
    # Naturals.Divide in the TLC profile, as Core computes it.
    for x, y, quotient in [(-1, 2, 0), (1, -2, 0), (-7, 2, -4), (7, -2, -4), (-7, -2, 3), (7, 2, 3),
                           (-(2**31), -1, -(2**31)), (-(2**31), 2**31 - 1, -2)]:
        assert natural_divide(x, y) == quotient, (x, y, natural_divide(x, y))
    for value, written in cases:
        assert json.dumps(exact_integer(value)) == written, (value, written)
        assert read_integer(json.loads(written)) == value, written
    # dive 0.2's bare 64-bit integers read exactly; a float or string is not one.
    for text, value in [("9007199254740993", 2**53 + 1), ("-9223372036854775808", -(2**63))]:
        assert read_integer(json.loads(text)) == value, text
    for other in ["1.5", "3.0", "true", '"7"', '{"int": "7", "x": 1}']:
        assert read_integer(json.loads(other)) is None, other
    for malformed in ['{"int": 7}', '{"int": "+7"}', '{"int": "-"}', '{"int": "1e3"}', '{"int": "1_0"}',
                      '{"int": "\\u0663"}', '{"int": "07"}', '{"int": "-0"}', '{"int": "' + '0' * 4301 + '1"}']:
        try:
            read_integer(json.loads(malformed))
        except Unsupported as error:
            assert str(error) == "malformed exact integer", (malformed, error)
        else:
            raise AssertionError(malformed)
    # More than 4300 digits stands for a value just outside the engine's range.
    huge = '{"int": "' + "9" * 4301 + '"}'
    assert read_integer(json.loads(huge)) == 2**ENGINE_BITS
    assert read_integer(json.loads(huge.replace('"9', '"-9', 1))) == -(2**ENGINE_BITS)
    assert len(str(2**ENGINE_BITS - 1)) <= 4300
    print("exact integers: ok")


if __name__ == "__main__":
    main()
