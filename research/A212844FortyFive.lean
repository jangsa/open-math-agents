import FormalConjectures.OEIS.«212844»

/-!
# The values `45 * 2^v` in OEIS A212844

For `e ≥ 7`, the number `2^e - 45` has a prime divisor greater than 45.
The proof reduces the possible small prime divisors using `e` modulo 1260.
Six finite modular certificates exclude every resulting factorization.
Each certificate records a set of residues closed under multiplication by
its permitted primes.

The construction of a sequence index from a large prime divisor follows
Marcus Buffett's prime-part criterion in Left to Solve PR #3670.
-/

namespace A212844FortyFive

private def smallPrimes : List ℕ :=
  [11, 13, 19, 29, 37, 41, 43]

private def excludedPrimes : List (ℕ × ℕ) :=
  [(3, 2), (5, 4), (7, 3), (17, 8), (23, 11), (31, 5)]

private def exponentPeriod : ℕ := 1260

private def permitted (r : ℕ) : List ℕ :=
  smallPrimes.filter fun p => 2 ^ r % p == 45 % p

private structure Obstruction where
  bits : ℕ
  oddModulus : ℕ
  period : ℕ
  primes : List ℕ
  classes : List ℕ
  residues : List ℕ

private def Obstruction.modulus (row : Obstruction) : ℕ :=
  2 ^ row.bits * row.oddModulus

private def Obstruction.classPeriod (row : Obstruction) : ℕ :=
  exponentPeriod.gcd row.period

private def Obstruction.covers (row : Obstruction) (r : ℕ) : Bool :=
  row.classes.contains (r % row.classPeriod) &&
    (permitted r).all row.primes.contains

private def rows : List Obstruction := [
  ⟨2, 1, 1, [13, 29, 37, 41], [0],
    [1]⟩,
  ⟨7, 97, 48, [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [1, 19, 193, 361, 1307, 1657, 1713, 2209, 2825, 3667, 3931, 4011, 4193, 4331, 4723, 4795,
    5171, 5315, 6161, 6651, 6859, 7257, 7593, 7683, 7691, 7715, 7793, 9401, 9553, 10009, 11337,
    11491]⟩,
  ⟨1, 3, 2, [13, 37, 43], [1],
    [1]⟩,
  ⟨4, 41, 20, [11, 19, 29], [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 17],
    [1, 9, 11, 13, 19, 23, 29, 35, 67, 73, 75, 81, 93, 99, 101, 113, 117, 119, 121, 143, 147,
    149, 157, 159, 169, 171, 179, 181, 185, 207, 209, 211, 215, 227, 229, 235, 247, 253, 255,
    261, 293, 299, 305, 309, 315, 317, 319, 327, 331, 353, 355, 359, 361, 367, 377, 381, 385,
    397, 413, 415, 431, 433, 437, 455, 529, 547, 551, 553, 569, 571, 587, 599, 603, 607, 617,
    623, 625, 629, 631, 653]⟩,
  ⟨3, 61, 60, [19, 29, 41], [0, 1, 3, 4, 8, 9, 11, 16, 18, 20, 22, 23, 26, 27, 28, 33, 34, 37, 39, 40, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 55],
    [1, 3, 7, 9, 19, 21, 23, 25, 27, 29, 31, 37, 41, 49, 53, 55, 57, 63, 65, 69, 71, 73, 75, 79,
    81, 83, 85, 87, 93, 97, 101, 107, 111, 113, 121, 123, 131, 133, 137, 143, 147, 151, 157,
    159, 161, 163, 165, 169, 171, 173, 175, 179, 181, 187, 189, 191, 195, 203, 207, 213, 215,
    217, 219, 221, 223, 225, 235, 237, 241, 243, 249, 255, 257, 259, 261, 277, 279, 283, 287,
    289, 291, 295, 303, 311, 321, 333, 335, 339, 343, 347, 349, 353, 359, 361, 363, 369, 371,
    373, 379, 383, 385, 389, 393, 397, 399, 411, 421, 429, 437, 441, 443, 445, 449, 453, 455,
    471, 473, 475, 477, 483]⟩,
  ⟨1, 109, 36, [19, 29], [24],
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47,
    49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93,
    95, 97, 99, 101, 103, 105, 107, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133,
    135, 137, 139, 141, 143, 145, 147, 149, 151, 153, 155, 157, 159, 161, 163, 165, 167, 169,
    171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193, 195, 197, 199, 201, 203, 205,
    207, 209, 211, 213, 215, 217]⟩
]

private def Obstruction.valid (row : Obstruction) : Prop :=
  row.bits ≤ 7 ∧ 0 < row.oddModulus ∧ 0 < row.period ∧
  (2 ^ row.period ≡ 1 [MOD row.oddModulus]) ∧
  1 % row.modulus ∈ row.residues ∧
  (∀ i : Fin row.residues.length, ∀ j : Fin row.primes.length,
    (row.residues.get i * row.primes.get j) % row.modulus ∈ row.residues) ∧
  (∀ t : Fin row.period, t.val % row.classPeriod ∈ row.classes →
    ∀ i : Fin row.residues.length, (row.residues.get i + 45) % (2 ^ row.bits) = 0 →
    (row.residues.get i + 45) % row.oddModulus ≠ 2 ^ t.val % row.oddModulus)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
private theorem rows_valid : ∀ i : Fin rows.length, (rows.get i).valid := by
  unfold Obstruction.valid Nat.ModEq
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
private theorem rows_cover :
    ∀ r : Fin exponentPeriod, rows.any (fun row => row.covers r.val) = true := by
  decide +kernel

private theorem small_prime (p : Fin 46) (hp : p.val.Prime) (h2 : p.val ≠ 2) :
    p.val ∈ smallPrimes ∨ p.val ∈ excludedPrimes.map Prod.fst := by
  revert hp h2
  revert p
  decide +kernel

private theorem small_period (p : ℕ) (hp : p ∈ smallPrimes) :
    2 ^ exponentPeriod ≡ 1 [MOD p] := by
  have checks : ∀ i : Fin smallPrimes.length,
      2 ^ exponentPeriod % (smallPrimes.get i) = 1 % (smallPrimes.get i) := by
    decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact checks ⟨i, hi⟩

private theorem reduce_exponent {a m period : ℕ}
    (h : a ^ period ≡ 1 [MOD m]) (e : ℕ) :
    a ^ e ≡ a ^ (e % period) [MOD m] := by
  conv_lhs => rw [← Nat.mod_add_div e period, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (h.pow (e / period)).mul_left (a ^ (e % period))

private theorem excluded_prime {p e : ℕ} (hp : p ∈ excludedPrimes.map Prod.fst)
    (h : 2 ^ e ≡ 45 [MOD p]) : False := by
  have checks : ∀ i : Fin excludedPrimes.length,
      let (q, d) := excludedPrimes.get i
      0 < d ∧ (2 ^ d ≡ 1 [MOD q]) ∧ ∀ t : Fin d, ¬ (2 ^ t.val ≡ 45 [MOD q]) := by
    unfold Nat.ModEq
    decide +kernel
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hp
  obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hpair
  have hc := checks ⟨j, hj⟩
  change (let (q, d) := excludedPrimes[j]
    0 < d ∧ (2 ^ d ≡ 1 [MOD q]) ∧ ∀ t : Fin d, ¬ (2 ^ t.val ≡ 45 [MOD q])) at hc
  rw [hval] at hc
  obtain ⟨period, hperiod, hn⟩ := hc
  exact hn ⟨e % pair.2, Nat.mod_lt _ period⟩ ((reduce_exponent hperiod e).symm.trans h)

private theorem products_mem (row : Obstruction)
    (h₁ : 1 % row.modulus ∈ row.residues)
    (hclosed : ∀ i : Fin row.residues.length, ∀ j : Fin row.primes.length,
      (row.residues.get i * row.primes.get j) % row.modulus ∈ row.residues)
    (ps : List ℕ) (hps : ∀ p ∈ ps, p ∈ row.primes) :
    ps.prod % row.modulus ∈ row.residues := by
  induction ps with
  | nil => simpa using h₁
  | cons p ps ih =>
    obtain ⟨i, hi, hval⟩ := List.getElem_of_mem
      (ih fun q hq => hps q (List.mem_cons_of_mem p hq))
    obtain ⟨j, hj, hpval⟩ := List.getElem_of_mem (hps p (by simp))
    have hc := hclosed ⟨i, hi⟩ ⟨j, hj⟩
    change (row.residues[i] * row.primes[j]) % row.modulus ∈ row.residues at hc
    rw [hval, hpval, Nat.mod_mul_mod, Nat.mul_comm] at hc
    simpa only [List.prod_cons] using hc

/-- Every `2^e - 45` with `e ≥ 7` has a prime factor greater than 45. -/
theorem large_prime_factor (e : ℕ) (he : 7 ≤ e) :
    ∃ p : ℕ, p.Prime ∧ 45 < p ∧ p ∣ 2 ^ e - 45 := by
  let N := 2 ^ e - 45
  have hlarge : 45 < 2 ^ e :=
    (by decide : 45 < 2 ^ 7).trans_le (Nat.pow_le_pow_right (by decide) he)
  have hN : 0 < N := Nat.sub_pos_of_lt hlarge
  have hsum : N + 45 = 2 ^ e := Nat.sub_add_cancel hlarge.le
  by_contra! hnone
  let r := e % exponentPeriod
  obtain ⟨row, hrow, hcover⟩ := List.any_eq_true.mp
    (rows_cover ⟨r, Nat.mod_lt _ (by decide)⟩)
  obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hrow
  let row := rows.get ⟨idx, hi⟩
  have hrowcover : row.covers r = true := hcover
  obtain ⟨hbits, _, hperiod, hpow, hone, hclosed, hsep⟩ := rows_valid ⟨idx, hi⟩
  have hcoverParts := Bool.and_eq_true_iff.mp hrowcover
  have hclass := List.contains_iff_mem.mp hcoverParts.1
  have hsubset := List.all_eq_true.mp hcoverParts.2
  have hfactor (p : ℕ) (hp : p ∈ N.primeFactorsList) : p ∈ row.primes := by
    have hpPrime := Nat.prime_of_mem_primeFactorsList hp
    have hdiv := Nat.dvd_of_mem_primeFactorsList hp
    have hle : p ≤ 45 := by
      by_contra! hgt
      exact hnone p hpPrime hgt hdiv
    have hcong : (2 ^ e) ≡ 45 [MOD p] :=
      ((Nat.modEq_iff_dvd' hlarge.le).mpr hdiv).symm
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hpow2 : 2 ^ e ≡ 0 [MOD 2] :=
        Nat.modEq_zero_iff_dvd.mpr (by
          simpa using pow_dvd_pow (2 : ℕ) (show 1 ≤ e by omega))
      exact (by decide : ¬ 45 ≡ 0 [MOD 2]) (hcong.symm.trans hpow2)
    have hpSmall : p ∈ smallPrimes :=
      (small_prime ⟨p, by omega⟩ hpPrime hp2).resolve_right
        (fun hpExcluded => excluded_prime hpExcluded hcong)
    have hpRes : 2 ^ r ≡ 45 [MOD p] :=
      (reduce_exponent (small_period p hpSmall) e).symm.trans hcong
    apply List.contains_iff_mem.mp
    apply hsubset p
    exact List.mem_filter.mpr ⟨hpSmall, beq_iff_eq.mpr hpRes⟩
  have hx : N % row.modulus ∈ row.residues := by
    rw [← Nat.prod_primeFactorsList (Nat.ne_of_gt hN)]
    exact products_mem row hone hclosed N.primeFactorsList hfactor
  obtain ⟨ix, hix, hresidue⟩ := List.getElem_of_mem hx
  let t : Fin row.period := ⟨e % row.period, Nat.mod_lt _ hperiod⟩
  have ht : t.val % row.classPeriod ∈ row.classes := by
    change e % row.period % row.classPeriod ∈ row.classes
    have hperiodDvd : row.classPeriod ∣ row.period :=
      Nat.gcd_dvd_right exponentPeriod row.period
    have hcommonDvd : row.classPeriod ∣ exponentPeriod :=
      Nat.gcd_dvd_left exponentPeriod row.period
    rw [Nat.mod_mod_of_dvd _ hperiodDvd]
    change e % exponentPeriod % row.classPeriod ∈ row.classes at hclass
    rwa [Nat.mod_mod_of_dvd _ hcommonDvd] at hclass
  have hxcong : row.residues[ix] + 45 ≡ 2 ^ e [MOD row.modulus] := by
    rw [hresidue, ← hsum]
    exact (Nat.mod_modEq _ _).add_right _
  have hlow : (row.residues[ix] + 45) % (2 ^ row.bits) = 0 :=
    (hxcong.of_dvd (Nat.dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (hbits.trans he)))
  have hodd : (row.residues[ix] + 45) % row.oddModulus =
      2 ^ t.val % row.oddModulus :=
    (hxcong.of_dvd (Nat.dvd_mul_left _ _)).trans (reduce_exponent hpow e)
  exact (hsep t ht ⟨ix, hix⟩ hlow) hodd

private theorem two_pow_prime_extension (c p : ℕ) (hp : p.Prime) :
    (2 : ℕ) ^ (c * p + 2) ≡ 2 ^ (c + 2) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [pow_add, pow_add, Nat.mul_comm c p, pow_mul, ZMod.pow_card]

private theorem prime_part (v p : ℕ) (hp : p.Prime) (hbig : 45 < p)
    (hdvd : p ∣ 2 ^ (2 ^ v + 2 - v) - 45) (he : 7 ≤ 2 ^ v + 2 - v) :
    OeisA212844.a (2 ^ v * p) = 45 * 2 ^ v := by
  have hlarge : 45 < 2 ^ (2 ^ v + 2 - v) :=
    (by decide : 45 < 2 ^ 7).trans_le (Nat.pow_le_pow_right (by decide) he)
  have hres := ((Nat.modEq_iff_dvd' hlarge.le).mpr hdvd).symm
  have hv : v < 2 ^ v := Nat.lt_two_pow_self
  have hC : 0 < 2 ^ v := by positivity
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  rw [Nat.mul_comm 45]
  apply Nat.mod_eq_of_modEq _ (Nat.mul_lt_mul_of_pos_left hbig hC)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (ho.coprime_two_left.pow_left v)).mp
  refine ⟨?_, (two_pow_prime_extension (2 ^ v) p hp).trans ?_⟩
  · have hCp : 2 ^ v ≤ 2 ^ v * p := Nat.le_mul_of_pos_right _ hp.pos
    have hm := Nat.modEq_zero_iff_dvd.mpr
      (pow_dvd_pow 2 (show v ≤ 2 ^ v * p + 2 by omega))
    exact hm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).symm
  · have hs : 2 ^ v + 2 = v + (2 ^ v + 2 - v) := by omega
    conv_lhs => rw [hs, pow_add]
    exact hres.mul_left (2 ^ v)

private def binaryPower (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let x := binaryPower m fuel (e / 2)
    (2 ^ (e % 2) * x * x) % m

private theorem binaryPower_correct (m fuel e : ℕ) (he : e < 2 ^ fuel) :
    binaryPower m fuel e ≡ 2 ^ e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    obtain rfl : e = 0 := by simpa using he
    simpa only [binaryPower, pow_zero] using Nat.mod_modEq 1 m
  | succ fuel ih =>
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    have hrec := ih _ hhalf
    have hpower : 2 ^ (e % 2) * 2 ^ (e / 2) * 2 ^ (e / 2) = 2 ^ e := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [binaryPower, ← hpower]
    exact (Nat.mod_modEq _ _).trans (((Nat.ModEq.refl _).mul hrec).mul hrec)

private theorem witness (m k fuel : ℕ) (hm : 0 < m) (hk : k < m)
    (he : m + 2 < 2 ^ fuel) (hc : binaryPower m fuel (m + 2) = k) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = k := by
  have h := (binaryPower_correct m fuel (m + 2) he).symm
  rw [hc] at h
  exact ⟨m, hm, Nat.mod_eq_of_modEq h hk⟩

/-- All nonnegative powers of two times 45 occur in A212844. -/
theorem all_dyadic_multiples (v : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 45 * 2 ^ v := by
  match v with
  | 0 => exact witness 4187 45 13 (by decide) (by decide) (by decide) (by decide)
  | 1 => exact witness 7186661 90 23 (by decide) (by decide) (by decide) (by decide)
  | 2 => exact witness 345119 180 19 (by decide) (by decide) (by decide) (by decide)
  | v + 3 =>
    have hv : v + 8 ≤ 2 ^ (v + 3) := by
      induction v with
      | zero => decide
      | succ v ih =>
        rw [show v + 1 + 3 = (v + 3) + 1 by omega, pow_succ]
        omega
    have he : 7 ≤ 2 ^ (v + 3) + 2 - (v + 3) := by omega
    obtain ⟨p, hp, hbig, hdvd⟩ := large_prime_factor _ he
    exact ⟨2 ^ (v + 3) * p, Nat.mul_pos (by positivity) hp.pos,
      prime_part (v + 3) p hp hbig hdvd he⟩

end A212844FortyFive
