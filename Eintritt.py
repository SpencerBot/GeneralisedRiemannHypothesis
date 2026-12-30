"""Endliche Prüfung der Eintrittswerte U(p/2) mit rationalen Einschließungen.

θ_Q(t) = φ(Q) Σ_{ℓ ≤ t, ℓ prim, Q | ℓ−1} log ℓ.
U(p/2) = log 2 − ∫_{p/2}^p θ_Q(t) dt/t².
Die Grenze 211 gilt nur für diese Prüfung. Es folgt keine asymptotische Schranke.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt


def reihe(z, n):
    """2 atanh(z), 0 ≤ z ≤ 1/3. Nach n Gliedern majorisiert eine
    geometrische Reihe den Rest mit erstem Nenner 2n+1.
    """
    s, t = F(0), 2*z
    for k in range(n):
        s += t / (2*k + 1)
        t *= z*z
    return s, s + t / ((2*n + 1) * (1 - z*z))


@lru_cache(None)
def logarithmus(m, n):
    # m = 2^k u mit 1 ≤ u < 2. Alle Operationen erfolgen in Q.
    k = m.bit_length() - 1
    u = F(m, 1 << k)
    a, b = reihe(F(1, 3), n)
    c, d = reihe((u - 1) / (u + 1), n)
    return k*a + c, k*b + d


def integral(p, phi, primzahlen):
    # An jeder ganzen Stelle teilen, auch wenn dort kein Sprung liegt.
    # Der linke Wert gilt bis zur nächsten Grenze. Der Wert bei p ist egal.
    a = F(p, 2)
    koeff = {ell: F(0) for ell in primzahlen if ell < p}
    for b in range(p//2 + 1, p + 1):
        gewicht = phi * (1/a - F(1, b))
        for ell in koeff:
            if ell <= a:
                koeff[ell] += gewicht
        a = F(b)
    return koeff


def eintritt(p, phi, primzahlen):
    return {ell: phi * min(F(1, p), F(1, ell) - F(1, p))
            for ell in primzahlen if ell < p}


def intervall(koeff):
    # Alle Koeffizienten des Integrals sind positiv. An beiden Enden
    # der Differenz müssen die entgegengesetzten Grenzen abgezogen werden.
    for n in (20, 40, 80):
        lo, hi = logarithmus(2, n)
        for ell, c in koeff.items():
            a, b = logarithmus(ell, n)
            lo -= c*b
            hi -= c*a
        if lo > 0 or hi < 0:
            return lo, hi
    raise ArithmeticError("Kein Vorzeichen zertifiziert")


def main():
    prim = [p for p in range(2, 212)
            if all(p % d for d in range(2, isqrt(p) + 1))]
    for q in (1, 3, 5):
        phi = sum(gcd(q, i) == 1 for i in range(1, q + 1))
        klasse = [p for p in prim if (p - 1) % q == 0]
        positiv = 0
        for p in klasse:
            werte = eintritt(p, phi, klasse)
            if integral(p, phi, klasse) != werte:
                raise ArithmeticError(f"Koeffizienten verschieden bei Q={q}, p={p}")
            lo, hi = intervall(werte)
            positiv += lo > 0
            if (q, p) in ((1, 5), (3, 13)):
                # Nur die Anzeige wird nach außen auf ein gröberes Gitter gelegt.
                a, b = (lo * 10**15) // 1, -((-hi * 10**15) // 1)
                print(f"Q={q}, p={p}  {a} <= 10^15 U(p/2) <= {b}")
        print(f"Q={q}  {len(klasse)} Koeffizientenvergleiche bestanden,"
              f" {positiv} positiv, {len(klasse)-positiv} negativ")
    print("Nur Primzahlen bis 211 geprüft. Keine Aussage über die unendliche Folge.")


if __name__ == "__main__":
    main()
