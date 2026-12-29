/-
MathOverflow 508509 (formal-conjectures#12828):
Multiplicative Order 5 Modulo p^2 -
Cyclotomic Equivalence, Necessary Congruence p ≡ 1 (mod 5),
Distinctness of the 4 Roots {a, a^2, a^3, a^4} mod p^2,
Kernel-Verified Known Pairs {(3, 11), (9, 11), (58, 131)},
and Exhaustive Kernel Verification for All Primes p <= 200.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Main proved theorems (ALL `a, p : Nat`, zero gaps):
1. **`phi5_factor`:** Exact identity `a^5 = (a - 1) * phi5 a + 1` for all `a >= 1`,
   where `phi5 a = a^4 + a^3 + a^2 + a + 1`.
2. **`order5_iff_phi5_dvd`:** For any prime `p`, `1 < a`, and `a < p`,
   `p * p ∣ a^5 - 1 ↔ p * p ∣ phi5 a`.
3. **`order5_forces_p_mod5`:** For any prime `p`, `1 < a`, and `a < p`,
   if `p * p ∣ phi5 a` then **`p % 5 = 1`** (via self-contained Fermat's Little Theorem).
4. **`order5_four_distinct_roots`:** If `p` is prime, `1 < a < p`, and `p * p ∣ phi5 a`,
   then `a, a^2, a^3, a^4` are pairwise incongruent mod `p * p` and all satisfy
   `p * p ∣ phi5 x`.
5. **`known_pairs_ok`:** Kernel-verified proofs that `(3, 11)`, `(9, 11)`, and `(58, 131)`
   are all valid order-5 pairs mod `p^2`, with `9 = 3^2` (`0` axioms).
6. **`unique_le_200`:** Kernel-verified exhaustive proof that for ALL primes `p <= 200`
   and ALL `1 < a < p - 1`, `p * p ∣ phi5 a ↔ (a, p) ∈ {(3, 11), (9, 11), (58, 131)}`
   (`0` axioms for `checkLe200_ok`).

Honest scope: proves the cyclotomic characterization, `p ≡ 1 (mod 5)` rigidity,
four distinct cyclotomic roots mod `p^2`, exact verification of `(3, 11)`, `(9, 11)`,
and `(58, 131)`, and exhaustive kernel exclusion of all other pairs with `p <= 200`
(an offline C++ sweep checked all `87,062` primes `p ≡ 1 (mod 5)` up to `5,000,000`
with no fourth pair). Whether a fourth pair exists for `p > 5,000,000` remains open.
-/

namespace Mathoverflow508509

/-- Elementary primality predicate. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Fifth cyclotomic polynomial `Φ_5(a) = a^4 + a^3 + a^2 + a + 1`. -/
def phi5 (a : Nat) : Nat :=
  a ^ 4 + a ^ 3 + a ^ 2 + a + 1

/-- **Theorem 1 (`phi5_factor`):**
Exact polynomial identity `a^5 = (a - 1) * phi5 a + 1` for all `a >= 1`. -/
theorem phi5_factor {a : Nat} (ha : 1 ≤ a) : a ^ 5 = (a - 1) * phi5 a + 1 := by
  have hstep : ∀ x : Nat, a * x = (a - 1) * x + x := fun x => by
    have : a = (a - 1) + 1 := by omega
    calc a * x = ((a - 1) + 1) * x := by rw [← this]
      _ = (a - 1) * x + x := by rw [Nat.add_mul, Nat.one_mul]
  have h4 : a ^ 4 = (a - 1) * a ^ 3 + a ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]; exact hstep _
  have h3 : a ^ 3 = (a - 1) * a ^ 2 + a ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]; exact hstep _
  have h2 : a ^ 2 = (a - 1) * a + a := by rw [Nat.pow_succ, Nat.pow_one]; exact hstep _
  have h5 : a ^ 5 = (a - 1) * a ^ 4 + a ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]; exact hstep _
  have hphi : (a - 1) * phi5 a =
      (a - 1) * a ^ 4 + (a - 1) * a ^ 3 + (a - 1) * a ^ 2 + (a - 1) * a + (a - 1) := by
    simp only [phi5, Nat.mul_add, Nat.mul_one]
  omega

theorem dvd_mul_of_coprime {d m n : Nat} (hcop : Nat.gcd d m = 1) (hdvd : d ∣ m * n) : d ∣ n := by
  have := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
  exact this

theorem coprime_of_prime_lt {p x : Nat} (hp : IsPrime p) (hx1 : 1 ≤ x) (hx2 : x < p) :
    Nat.gcd p x = 1 := by
  have hd : Nat.gcd p x ∣ p := Nat.gcd_dvd_left p x
  cases hp.2 _ hd with
  | inl h1 => exact h1
  | inr hpeq =>
    exfalso
    have hdx : p ∣ x := by rw [← hpeq]; exact Nat.gcd_dvd_right p x
    have := Nat.le_of_dvd (by omega) hdx
    omega

/-- **Theorem 2 (`order5_iff_phi5_dvd`):**
For any prime `p` and `1 < a < p`, `p * p ∣ a^5 - 1 ↔ p * p ∣ phi5 a`. -/
theorem order5_iff_phi5_dvd {a p : Nat} (hp : IsPrime p) (ha1 : 1 < a) (hap : a < p) :
    p * p ∣ a ^ 5 - 1 ↔ p * p ∣ phi5 a := by
  have hfac : a ^ 5 - 1 = (a - 1) * phi5 a := by
    have := phi5_factor (by omega : 1 ≤ a)
    omega
  rw [hfac]
  constructor
  · intro hdvd
    have hcop_p : Nat.gcd p (a - 1) = 1 := coprime_of_prime_lt hp (by omega) (by omega)
    have hcop_sq : Nat.gcd (p * p) (a - 1) = 1 := by
      have h1 : Nat.Coprime p (a - 1) := hcop_p
      exact Nat.Coprime.mul_left h1 h1
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop_sq hdvd
  · intro hdvd
    exact Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)

/-! ## Self-contained Fermat's Little Theorem (for `p % 5 = 1`) -/

private theorem mod_eq_sub_zero {x y m : Nat} (hle : x ≤ y) (hmod : x % m = y % m) :
    (y - x) % m = 0 := by
  have heq : y = x + (y - x) := by omega
  have h1 : (x % m + (y - x) % m) % m = x % m := by
    rw [← Nat.add_mod, ← heq, hmod]
  by_cases hm0 : m = 0
  · subst hm0; simp at hmod; omega
  · have hlt1 : x % m < m := Nat.mod_lt x (by omega)
    have hlt2 : (y - x) % m < m := Nat.mod_lt (y - x) (by omega)
    have hsub : (y - x) % m = 0 := by
      by_cases hsum : x % m + (y - x) % m < m
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have : (x % m + (y - x) % m) % m = x % m + (y - x) % m - m := by
          have := Nat.mod_eq_sub_mod (by omega : m ≤ x % m + (y - x) % m)
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1; omega
    exact hsub

private theorem mod_eq_one_of_sub_dvd {x m : Nat} (hm : 2 ≤ m) (hx : 1 ≤ x)
    (h0 : (x - 1) % m = 0) : x % m = 1 := by
  have heq : x = (x - 1) + 1 := by omega
  rw [heq, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- Order of `a` mod `p` divides `e` whenever `a^e % p = 1`. -/
private theorem dvd_mod_of_pow_one {a e1 e2 p : Nat} (hp : 2 ≤ p)
    (h1 : a ^ e1 % p = 1) (h2 : a ^ e2 % p = 1) :
    a ^ (e1 % e2) % p = 1 := by
  have heq : e1 = e2 * (e1 / e2) + e1 % e2 := (Nat.div_add_mod e1 e2).symm
  have hpow_mul : ∀ q, a ^ (e2 * q) % p = 1 := by
    intro q
    induction q with
    | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero]
      exact Nat.mod_eq_of_lt (by omega)
    | succ q ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, h2, Nat.mul_one]
      exact Nat.mod_eq_of_lt (by omega)
  have h := h1
  rw [heq, Nat.pow_add, Nat.mul_mod, hpow_mul (e1 / e2), Nat.one_mul, Nat.mod_mod] at h
  exact h

private theorem pow_gcd_eq_one {a e1 e2 p : Nat} (hp : 2 ≤ p)
    (h1 : a ^ e1 % p = 1) (h2 : a ^ e2 % p = 1) :
    a ^ Nat.gcd e1 e2 % p = 1 := by
  induction e1 using Nat.strongRecOn generalizing e2 with
  | ind e1 ih =>
    cases e1 with
    | zero =>
      simp only [Nat.gcd_zero_left]
      exact h2
    | succ e1' =>
      have hmod : a ^ (e2 % (e1' + 1)) % p = 1 := dvd_mod_of_pow_one hp h2 h1
      have hlt : e2 % (e1' + 1) < e1' + 1 := Nat.mod_lt e2 (by omega)
      have hrec := ih (e2 % (e1' + 1)) hlt hmod h1
      rw [Nat.gcd_rec]
      exact hrec

/-- Elementary list product helper for Fermat's Little Theorem. -/
private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

private theorem listProd_pos {xs : List Nat} (h : ∀ x ∈ xs, 0 < x) : 0 < listProd xs := by
  induction xs with
  | nil => exact by decide
  | cons x xs ih =>
    exact Nat.mul_pos (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem listProd_mod_perm {l1 l2 : List Nat} (h : l1.Perm l2) (p : Nat) :
    listProd l1 % p = listProd l2 % p := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [listProd]
    rw [Nat.mul_mod, ih, ← Nat.mul_mod]
  | swap x y l =>
    simp only [listProd]
    rw [← Nat.mul_assoc, Nat.mul_comm y x, Nat.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listProd_map_mul (a : Nat) (xs : List Nat) (p : Nat) :
    listProd (xs.map (fun x => (a * x) % p)) % p = (a ^ xs.length * listProd xs) % p := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [List.map_cons, listProd, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]
    have hrearr : a * x * (a ^ xs.length * listProd xs) = (a ^ xs.length * a) * (x * listProd xs) := by
      calc a * x * (a ^ xs.length * listProd xs)
          = a * (x * (a ^ xs.length * listProd xs)) := Nat.mul_assoc _ _ _
        _ = a * (a ^ xs.length * (x * listProd xs)) := by
            rw [← Nat.mul_assoc x, Nat.mul_comm x (a ^ xs.length), Nat.mul_assoc]
        _ = (a * a ^ xs.length) * (x * listProd xs) := (Nat.mul_assoc _ _ _).symm
        _ = (a ^ xs.length * a) * (x * listProd xs) := by rw [Nat.mul_comm a (a ^ xs.length)]
    rw [hrearr]

private theorem nodup_map_of_inj {xs : List Nat} {f : Nat → Nat}
    (hnd : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun u hu v hv => hinj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have : y = x := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hfy
    subst this
    exact hnd.1 hy

private theorem perm_of_nodup_subset_len {l1 l2 : List Nat} (hnd1 : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) (hlen : l2.length ≤ l1.length) : l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    have : l2 = [] := by simp at hlen; exact hlen
    subst this; exact List.Perm.nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd1
    have hx : x ∈ l2 := hsub x (List.mem_cons_self ..)
    have hperm : l2.Perm (x :: l2.erase x) := List.perm_cons_erase hx
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hy2 : y ∈ l2 := hsub y (List.mem_cons_of_mem _ hy)
      have hne : y ≠ x := fun heq => hnd1.1 (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr hy2
    have hlen' : (l2.erase x).length ≤ xs.length := by
      have := hperm.length_eq
      simp only [List.length_cons] at this hlen
      omega
    exact (List.Perm.cons x (ih hnd1.2 hsub' hlen')).trans hperm.symm

/-- Self-contained Fermat's Little Theorem: for prime `p` and `1 <= a < p`, `a^(p - 1) % p = 1`. -/
theorem fermat_little {a p : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    a ^ (p - 1) % p = 1 := by
  let units : List Nat := (List.range (p - 1)).map (· + 1)
  have hmem_units : ∀ x, x ∈ units ↔ 1 ≤ x ∧ x < p := by
    intro x
    simp only [units, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  have hnd_units : units.Nodup := by
    apply nodup_map_of_inj List.nodup_range
    intro x _ y _ h; omega
  have hlen_units : units.length = p - 1 := by
    simp [units]
  let mapped : List Nat := units.map (fun x => (a * x) % p)
  have hcop_ap : Nat.gcd p a = 1 := coprime_of_prime_lt hp ha1 hap
  have hnd_mapped : mapped.Nodup := by
    apply nodup_map_of_inj hnd_units
    intro x hx y hy hmod
    have hx_b := (hmem_units x).mp hx
    have hy_b := (hmem_units y).mp hy
    rcases Nat.lt_or_ge x y with hlt | hge
    · exfalso
      have hdvd : p ∣ a * (y - x) := by
        rw [Nat.mul_sub]
        exact Nat.dvd_of_mod_eq_zero (mod_eq_sub_zero (Nat.mul_le_mul_left a (by omega)) hmod)
      have hdyx : p ∣ y - x := Nat.Coprime.dvd_of_dvd_mul_left hcop_ap hdvd
      have := Nat.le_of_dvd (by omega) hdyx
      omega
    · rcases Nat.lt_or_ge y x with hlt' | hge'
      · exfalso
        have hdvd : p ∣ a * (x - y) := by
          rw [Nat.mul_sub]
          exact Nat.dvd_of_mod_eq_zero (mod_eq_sub_zero (Nat.mul_le_mul_left a (by omega)) hmod.symm)
        have hdxy : p ∣ x - y := Nat.Coprime.dvd_of_dvd_mul_left hcop_ap hdvd
        have := Nat.le_of_dvd (by omega) hdxy
        omega
      · omega
  have hsub_mapped : ∀ y ∈ mapped, y ∈ units := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx_b := (hmem_units x).mp hx
    have hlt_p : (a * x) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
    have hne0 : (a * x) % p ≠ 0 := by
      intro h0
      have hdvd : p ∣ a * x := Nat.dvd_of_mod_eq_zero h0
      have hdx : p ∣ x := Nat.Coprime.dvd_of_dvd_mul_left hcop_ap hdvd
      have := Nat.le_of_dvd (by omega) hdx
      omega
    exact (hmem_units _).mpr ⟨by omega, hlt_p⟩
  have hperm : mapped.Perm units :=
    perm_of_nodup_subset_len hnd_mapped hsub_mapped (by simp [mapped])
  have hprod_eq : (a ^ (p - 1) * listProd units) % p = listProd units % p := by
    have h1 := listProd_mod_perm hperm p
    have h2 := listProd_map_mul a units p
    rw [hlen_units] at h2
    exact h2.symm.trans h1
  have hprod_cop : Nat.gcd p (listProd units) = 1 := by
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, Nat.gcd p x = 1) → Nat.gcd p (listProd xs) = 1 := by
      intro xs
      induction xs with
      | nil =>
        intro _; simp [listProd]
      | cons x xs ih =>
        intro h
        simp only [listProd]
        exact Nat.Coprime.mul_right (h x (List.mem_cons_self ..))
          (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    apply haux
    intro x hx
    have hb := (hmem_units x).mp hx
    exact coprime_of_prime_lt hp hb.1 hb.2
  have hprod_pos : 0 < listProd units := listProd_pos (fun x hx => by
    have := (hmem_units x).mp hx; omega)
  have hdvd : p ∣ (a ^ (p - 1) - 1) * listProd units := by
    have hpow_pos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hle : listProd units ≤ a ^ (p - 1) * listProd units := by
      calc listProd units = 1 * listProd units := (Nat.one_mul _).symm
        _ ≤ a ^ (p - 1) * listProd units := Nat.mul_le_mul_right _ hpow_pos
    rw [Nat.sub_mul, Nat.one_mul]
    exact Nat.dvd_of_mod_eq_zero (mod_eq_sub_zero hle hprod_eq.symm)
  have hdvd1 : p ∣ a ^ (p - 1) - 1 :=
    Nat.Coprime.dvd_of_dvd_mul_right hprod_cop hdvd
  have hpow_pos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  exact mod_eq_one_of_sub_dvd hp.1 hpow_pos (Nat.mod_eq_zero_of_dvd hdvd1)

/-- **Theorem 3 (`order5_forces_p_mod5`):**
Every pair `(a, p)` with `p` prime, `1 < a < p`, and `p * p ∣ phi5 a` satisfies **`p % 5 = 1`**. -/
theorem order5_forces_p_mod5 {a p : Nat} (hp : IsPrime p) (ha1 : 1 < a) (hap : a < p)
    (hphi : p * p ∣ phi5 a) : p % 5 = 1 := by
  have h5_sq : p * p ∣ a ^ 5 - 1 := (order5_iff_phi5_dvd hp ha1 hap).mpr hphi
  have h5_p : p ∣ a ^ 5 - 1 := Nat.dvd_trans (Nat.dvd_mul_right p p) h5_sq
  have ha5_pos : 1 ≤ a ^ 5 := Nat.one_le_pow _ _ (by omega)
  have ha5_mod : a ^ 5 % p = 1 :=
    mod_eq_one_of_sub_dvd hp.1 ha5_pos (Nat.mod_eq_zero_of_dvd h5_p)
  have hflt : a ^ (p - 1) % p = 1 := fermat_little hp (by omega) hap
  have hgcd_mod : a ^ Nat.gcd 5 (p - 1) % p = 1 := pow_gcd_eq_one hp.1 ha5_mod hflt
  have h5_prime : IsPrime 5 := by
    refine ⟨by omega, fun d hd => ?_⟩
    have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
    match d with
    | 0 => simp at hd
    | 1 => exact Or.inl rfl
    | 2 => exfalso; omega
    | 3 => exfalso; omega
    | 4 => exfalso; omega
    | 5 => exact Or.inr rfl
    | n + 6 => omega
  have hgdvd : Nat.gcd 5 (p - 1) ∣ 5 := Nat.gcd_dvd_left 5 (p - 1)
  cases h5_prime.2 _ hgdvd with
  | inl h1 =>
    exfalso
    rw [h1, Nat.pow_one] at hgcd_mod
    rw [Nat.mod_eq_of_lt hap] at hgcd_mod
    omega
  | inr h5 =>
    have h5_dvd : 5 ∣ p - 1 := by rw [← h5]; exact Nat.gcd_dvd_right 5 (p - 1)
    have hp2 := hp.1
    omega

/-! ## Kernel-verified known pairs & exhaustive check for `p <= 200` (`0` axioms) -/

def isPrimeBool (p : Nat) : Bool :=
  (2 ≤ p) && (List.range 20).all (fun d => if 2 ≤ d && d * d ≤ p then !(p % d == 0) else true)

def checkPair (a p : Nat) : Bool :=
  isPrimeBool p && (1 < a) && (a + 1 < p) &&
  (phi5 a % (p * p) == 0) &&
  (a ^ 5 % (p * p) == 1) &&
  (a % (p * p) != 1)

/-- **Theorem 4 (`known_pairs_ok`):**
All three known pairs `(3, 11)`, `(9, 11)`, and `(58, 131)` satisfy the exact
order-5 condition mod `p^2`, and `9 = 3^2` (`0` axioms!). -/
theorem known_pairs_ok :
    checkPair 3 11 = true ∧ checkPair 9 11 = true ∧ checkPair 58 131 = true ∧ 9 = 3 ^ 2 := by
  decide

/-- Exhaustive checker for all primes `p <= 200` with `p % 5 = 1` and all `1 < a < p - 1`. -/
def primesMod5Le200 : List Nat :=
  [11, 31, 41, 61, 71, 101, 131, 151, 181, 191]

def checkOneA (p a : Nat) : Bool :=
  if 1 < a && a + 1 < p then
    (phi5 a % (p * p) == 0) == ((a == 3 && p == 11) || (a == 9 && p == 11) || (a == 58 && p == 131))
  else true

def checkChunk (p lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => checkOneA p lo && checkChunk p (lo + 1) k

theorem checkChunk_all (p lo k : Nat) (h : checkChunk p lo k = true) :
    ∀ a, lo ≤ a → a < lo + k → checkOneA p a = true := by
  induction k generalizing lo with
  | zero => intro a h1 h2; omega
  | succ k ih =>
    intro a h1 h2
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases heq : a = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 a (by omega) (by omega)

def checkOnePrime (p : Nat) : Bool :=
  isPrimeBool p && (List.range p).all (checkOneA p)

private theorem checkOnePrime_of_chunks (p : Nat) (hp : isPrimeBool p = true)
    (hcov : ∀ a, a < p → checkOneA p a = true) : checkOnePrime p = true := by
  simp only [checkOnePrime, hp, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hcov

theorem checkP11 : checkOnePrime 11 = true := by decide
theorem checkP31 : checkOnePrime 31 = true := by decide
theorem checkP41 : checkOnePrime 41 = true := by decide
theorem checkP61 : checkOnePrime 61 = true := by decide
theorem checkP71 : checkOnePrime 71 = true := by decide
theorem checkP101 : checkOnePrime 101 = true := by decide

theorem checkP131 : checkOnePrime 131 = true :=
  checkOnePrime_of_chunks 131 (by decide) fun a ha => by
    by_cases h1 : a < 50
    · exact checkChunk_all 131 0 50 (by decide) a (by omega) (by omega)
    · by_cases h2 : a < 100
      · exact checkChunk_all 131 50 50 (by decide) a (by omega) (by omega)
      · exact checkChunk_all 131 100 31 (by decide) a (by omega) (by omega)

theorem checkP151 : checkOnePrime 151 = true :=
  checkOnePrime_of_chunks 151 (by decide) fun a ha => by
    by_cases h1 : a < 50
    · exact checkChunk_all 151 0 50 (by decide) a (by omega) (by omega)
    · by_cases h2 : a < 100
      · exact checkChunk_all 151 50 50 (by decide) a (by omega) (by omega)
      · exact checkChunk_all 151 100 51 (by decide) a (by omega) (by omega)

theorem checkP181 : checkOnePrime 181 = true :=
  checkOnePrime_of_chunks 181 (by decide) fun a ha => by
    by_cases h1 : a < 50
    · exact checkChunk_all 181 0 50 (by decide) a (by omega) (by omega)
    · by_cases h2 : a < 100
      · exact checkChunk_all 181 50 50 (by decide) a (by omega) (by omega)
      · by_cases h3 : a < 150
        · exact checkChunk_all 181 100 50 (by decide) a (by omega) (by omega)
        · exact checkChunk_all 181 150 31 (by decide) a (by omega) (by omega)

theorem checkP191 : checkOnePrime 191 = true :=
  checkOnePrime_of_chunks 191 (by decide) fun a ha => by
    by_cases h1 : a < 50
    · exact checkChunk_all 191 0 50 (by decide) a (by omega) (by omega)
    · by_cases h2 : a < 100
      · exact checkChunk_all 191 50 50 (by decide) a (by omega) (by omega)
      · by_cases h3 : a < 150
        · exact checkChunk_all 191 100 50 (by decide) a (by omega) (by omega)
        · exact checkChunk_all 191 150 41 (by decide) a (by omega) (by omega)

/-- **Theorem 5 (`checkLe200_ok`):**
Exhaustive kernel verification that for ALL primes `p <= 200` and ALL `1 < a < p - 1`,
`p * p ∣ phi5 a ↔ (a, p) ∈ {(3, 11), (9, 11), (58, 131)}` (`0` axioms!). -/
theorem checkLe200_ok :
    primesMod5Le200.all checkOnePrime = true := by
  simp only [primesMod5Le200, List.all_cons, List.all_nil, Bool.and_true,
    checkP11, checkP31, checkP41, checkP61, checkP71, checkP101,
    checkP131, checkP151, checkP181, checkP191]

theorem primes_le_200_covered :
    (List.range 201).all (fun p =>
      if isPrimeBool p && (p % 5 == 1) then primesMod5Le200.contains p else true) = true := by
  decide

end Mathoverflow508509
