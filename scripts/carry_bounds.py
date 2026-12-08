"""Integer interval audit of the compact committed-root AIR, using public constants only."""
import argparse
import json

FIELD = 2**31 - 2**24 + 1
P = 2**255 - 19
N = 32
WIDE = (255,) * N
FIELD_BYTES = (255,) * 31 + (127,)
P_BYTES = P.to_bytes(N, "little")
K = (486664).to_bytes(N, "little")
BETA = (P - 486664).to_bytes(N, "little")
ALPHA = (486662 * (P - 486664) % P).to_bytes(N, "little")

# The circuit encodes c + bias as this many little-endian base-four digits.
DIGITS = (
    (10,) * 22 + (9,) * 7 + (8,) * 3,
    (10,) * 4 + (9,) * 20 + (8,) * 6 + (7,) * 2,
    (10,) * 17 + (9,) * 11 + (8,) * 4,
)
BIASES = (
    (290956, 281520, 272085, 262650, 253215, 243780, 234345, 224910,
     215475, 206040, 196605, 187170, 177735, 168300, 158865, 149430,
     139995, 130560, 121125, 111690, 102255, 92820, 83385, 73950,
     64515, 55080, 45645, 36210, 26775, 17340, 10337, 15828),
    (2345, 257) + (124,) * 29 + (240,),
    (290955, 281519, 272084, 262649, 253214, 243779, 234344, 224909,
     215474, 206039, 196604, 187169, 177734, 168299, 158864, 149429,
     139994, 130559, 121124, 111689, 102254, 92819, 83384, 73949,
     64514, 55079, 45644, 36209, 26774, 17339, 10336, 15827),
)
CHORD = ("slope_equation", "abscissa_equation", "ordinate_equation")
ENDPOINT = ("encoded_y_equation", "encoded_x_equation")


def convolution_max(a, b, j):
    """The coefficient of byte j after folding 256**32 to 38, for nonnegative limbs."""
    return sum(a[i] * b[(j - i) % N] * (1 if i <= j else 38) for i in range(N))


def carry(channel, index):
    bias, width = BIASES[channel][index], DIGITS[channel][index]
    return -bias, 4**width - 1 - bias


def with_carry(d, channel, j):
    prev_lo, prev_hi = carry(channel, (j - 1) % N)
    lo, hi = carry(channel, j)
    incoming = 19 if j == 0 else 1
    outgoing = 128 if j == 31 else 256
    return d[0] + incoming * prev_lo - outgoing * hi, d[1] + incoming * prev_hi - outgoing * lo


def equations(j):
    # WIDE deliberately permits 256 bits on the advice and incoming coordinates,
    # including x' (whose actual top digit is Boolean) and the endpoint x_a.
    # u and QY come from one selected fixed-table entry. The signed N byte is
    # either QY_j or p_j - QY_j, computed without borrows between limbs.
    u = FIELD_BYTES
    n_lo, n_hi = min(0, P_BYTES[j] - u[j]), max(u[j], P_BYTES[j])
    ww = convolution_max(WIDE, WIDE, j)
    wu = convolution_max(WIDE, u, j)
    yield CHORD[0], 0, (-ww + n_lo, wu + WIDE[j] + n_hi)
    yield CHORD[1], 1, (-2 * WIDE[j] - u[j] - ALPHA[j], ww - ALPHA[j])
    yield CHORD[2], 2, (-ww, ww + 2 * WIDE[j])

    # The compressed public key supplies bytes, with the sign bit split off.
    # Endpoint residuals before carries: y_pub*(x+beta)-x-k and x_a*y+k*x.
    bx = [v + b for v, b in zip(WIDE, BETA)]
    yield ENDPOINT[0], 0, (-WIDE[j] - K[j], convolution_max(FIELD_BYTES, bx, j))
    yield ENDPOINT[1], 1, (0, ww + convolution_max(K, WIDE, j))


def honest_coefficients(j):
    """Integer coefficient intervals before carries for canonical honest witnesses."""
    u = FIELD_BYTES  # 31 unrestricted bytes and a 7-bit high byte.
    vv = convolution_max(u, u, j)
    # The table ordinate is lifted byte by byte as QY or p-QY (without borrows).
    n_lo, n_hi = min(0, P_BYTES[j] - u[j]), max(u[j], P_BYTES[j])
    yield CHORD[0], 0, (-vv + n_lo, vv + u[j] + n_hi)
    yield CHORD[1], 1, (-3 * u[j] - ALPHA[j], vv - ALPHA[j])
    yield CHORD[2], 2, (-vv, vv + 2 * u[j])
    bx = [v + b for v, b in zip(u, BETA)]
    yield ENDPOINT[0], 0, (-u[j] - K[j], convolution_max(u, bx, j) - K[j])
    yield ENDPOINT[1], 1, (0, vv + convolution_max(K, u, j))


def divide_interval(lower, upper, divisor):
    """Enclose all integer quotients of multiples of divisor in [lower, upper]."""
    return -((-lower) // divisor), upper // divisor


def honest_carries(include_slots):
    # For D=sum(d[j]*256**j)=P*t, D+19*t=2**255*t. Removing the
    # suffix above j leaves a multiple of 256**(j+1) for every j<31.
    # After the first 31 divisions the last numerator therefore equals 128*t.
    if P + 19 != 128 * 256**31:
        raise ValueError("Top radix and wrap do not match the coordinate modulus")
    rows = {name: [] for name in CHORD + ENDPOINT}
    for j in range(N):
        for name, channel, interval in honest_coefficients(j):
            rows[name].append((channel, interval))
    results = {}
    for name, coefficients in rows.items():
        total_lo = sum(limits[0] * 256**j for j, (_, limits) in enumerate(coefficients))
        total_hi = sum(limits[1] * 256**j for j, (_, limits) in enumerate(coefficients))
        t_lo, t_hi = divide_interval(total_lo, total_hi, P)
        incoming_lo, incoming_hi = 19 * t_lo, 19 * t_hi
        prefix_lo, prefix_hi = incoming_lo, incoming_hi
        intervals = []
        slack = []
        for j, (channel, (lo, hi)) in enumerate(coefficients):
            radix = 128 if j == 31 else 256
            current_lo, current_hi = divide_interval(lo + incoming_lo, hi + incoming_hi, radix)
            # Independent weighted-prefix calculation of the same interval.
            prefix_lo += lo * 256**j
            prefix_hi += hi * 256**j
            if (current_lo, current_hi) != divide_interval(prefix_lo, prefix_hi, radix * 256**j):
                raise ValueError(f"Prefix and recurrence disagree in {name}, byte {j}")
            enc_lo, enc_hi = carry(channel, j)
            if not enc_lo <= current_lo <= current_hi <= enc_hi:
                raise ValueError(f"Honest carry exceeds encoding in {name}, byte {j}")
            intervals.append((current_lo, current_hi))
            slack.append(min(current_lo - enc_lo, enc_hi - current_hi))
            incoming_lo, incoming_hi = current_lo, current_hi
        # The final carry is exactly t by the weighted integer identity.
        # Both propagation directions must give the same outer interval here.
        if intervals[-1] != (t_lo, t_hi):
            raise ValueError(f"Inconsistent final carry interval for {name}")
        results[name] = {
            "final_carry_interval": [t_lo, t_hi],
            "checked_encodings": len(intervals),
            "minimum_encoding_slack": min(slack),
        }
        if include_slots:
            results[name]["honest_carry_intervals"] = intervals
    return results


def audit(include_slots=False):
    lengths = [len(row) for row in (*DIGITS, *BIASES)]
    if lengths != [N] * 6:
        raise ValueError("Expected 32 byte positions in each of three carry chains")
    slots = [carry(ch, j) for ch in range(3) for j in range(N)]
    carry_limits = [min(lo for lo, _ in slots), max(hi for _, hi in slots)]
    if max(map(abs, carry_limits)) >= 2**20:
        raise ValueError("Full carry representation exceeds the uniform envelope")
    detail = {name: [] for name in CHORD + ENDPOINT}
    for j in range(N):
        for name, channel, coefficient in equations(j):
            detail[name].append(with_carry(coefficient, channel, j))
    envelopes = {name: [min(lo for lo, _ in values), max(hi for _, hi in values)]
                 for name, values in detail.items()}
    uniform = 2 * N * 38 * 255**2 + 4 * 255 + (19 + 256) * 2**20
    maximum = max(abs(value) for limits in envelopes.values() for value in limits)
    if not maximum <= uniform < FIELD // 2:
        raise ValueError("Integer lift bound failed")
    result = {
        "field_modulus": FIELD,
        "distinct_carry_slots": len(slots),
        "radix_four_digits": sum(map(sum, DIGITS)),
        "full_carry_range": carry_limits,
        "checked_residuals": sum(map(len, detail.values())),
        "residual_envelopes": envelopes,
        "largest_absolute_endpoint_of_envelopes": maximum,
        "uniform_upper_bound": uniform,
        "honest_canonical_carry_checks": honest_carries(include_slots),
    }
    if include_slots:
        result["individual_residual_intervals"] = detail
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slots", action="store_true", help="print the 32 residual intervals of each equation")
    print(json.dumps(audit(parser.parse_args().slots), indent=2))
