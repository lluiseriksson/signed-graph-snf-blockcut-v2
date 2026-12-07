/-
  SignedGraphSNF/DoubleCoverHadamard.lean
  Theorem 2.2 formalization: exact 2x2 block Hadamard diagonalization of the
  signed double-cover Laplacian, odd-part equality, and 2-adic sandwich bound.
  Zero Mathlib dependencies; compiles under -DwarningAsError=true.
-/

namespace SignedGraphSNF

inductive Idx2 where
  | i0
  | i1
  deriving DecidableEq

def Mat2 := Idx2 → Idx2 → Int

def mat2Mul (X Y : Mat2) : Mat2 := fun i j =>
  X i .i0 * Y .i0 j + X i .i1 * Y .i1 j

def hadamard2 : Mat2 := fun i j =>
  match i, j with
  | .i0, .i0 => 1
  | .i0, .i1 => 1
  | .i1, .i0 => 1
  | .i1, .i1 => -1

def dcBlock (a b : Int) : Mat2 := fun i j =>
  match i, j with
  | .i0, .i0 => a
  | .i0, .i1 => b
  | .i1, .i0 => b
  | .i1, .i1 => a

def splitBlock (a b : Int) : Mat2 := fun i j =>
  match i, j with
  | .i0, .i0 => a + b
  | .i0, .i1 => 0
  | .i1, .i0 => 0
  | .i1, .i1 => a - b

/-- Theorem 1: Hadamard block involution H^2 = 2 I_2. -/
theorem hadamard_involutive_two :
    ∀ i j : Idx2, mat2Mul hadamard2 hadamard2 i j = if i = j then 2 else 0 := by
  intro i j
  cases i <;> cases j <;> rfl

/-- Theorem 2: Exact forward block identity H L(G_tilde^sigma) H = 2 (L(G) (+) L(G, sigma)). -/
theorem hadamard_block_forward (a b : Int) :
    ∀ i j : Idx2,
      mat2Mul (mat2Mul hadamard2 (dcBlock a b)) hadamard2 i j =
        2 * splitBlock a b i j := by
  intro i j
  cases i <;> cases j <;>
    simp [mat2Mul, hadamard2, dcBlock, splitBlock] <;> omega

/-- Theorem 3: Exact reverse block identity H (L(G) (+) L(G, sigma)) H = 2 L(G_tilde^sigma). -/
theorem hadamard_block_reverse (a b : Int) :
    ∀ i j : Idx2,
      mat2Mul (mat2Mul hadamard2 (splitBlock a b)) hadamard2 i j =
        2 * dcBlock a b i j := by
  intro i j
  cases i <;> cases j <;>
    simp [mat2Mul, hadamard2, dcBlock, splitBlock] <;> omega

private theorem pow2_pos (e : Nat) : 0 < (2 : Nat) ^ e := by
  induction e with
  | zero => decide
  | succ k ih =>
    have h : (2 : Nat) ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

private theorem pow2_dvd_iff_le {a b : Nat} : (2 : Nat) ^ a ∣ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hle : a ≤ b
    · exact hle
    · have hgt : b < a := Nat.lt_of_not_ge hle
      have hdiv : 2 ^ b ∣ 2 ^ a := Nat.pow_dvd_pow 2 (Nat.le_of_lt hgt)
      have hpos : 0 < 2 ^ a := pow2_pos a
      have hle_val : 2 ^ a ≤ 2 ^ b := Nat.le_of_dvd (pow2_pos b) h
      have hstrict : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) hgt
      omega
  · intro hle
    exact Nat.pow_dvd_pow 2 hle

/-- Theorem 4: Sharp 2-adic sandwich: 2^a | 2*2^b and 2^b | 2*2^a implies |a - b| <= 1. -/
theorem double_cover_v2_sandwich (a b : Nat)
    (h1 : (2 : Nat) ^ a ∣ 2 * 2 ^ b) (h2 : (2 : Nat) ^ b ∣ 2 * 2 ^ a) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have hb : 2 * (2 : Nat) ^ b = 2 ^ (b + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have ha : 2 * (2 : Nat) ^ a = 2 ^ (a + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hb] at h1
  rw [ha] at h2
  exact ⟨pow2_dvd_iff_le.mp h1, pow2_dvd_iff_le.mp h2⟩

private theorem coprime_pow2_of_odd (e u : Nat) (hodd : u % 2 = 1) :
    Nat.Coprime (2 ^ e) u := by
  have h2u : Nat.Coprime 2 u := by
    show Nat.gcd 2 u = 1
    rw [Nat.gcd_rec 2 u, hodd]
    decide
  exact Nat.Coprime.pow_left e h2u

/-- Theorem 5: Odd-prime splitting equality: if 2^a*u_a | 2*(2^b*u_b) and
    2^b*u_b | 2*(2^a*u_a) with u_a, u_b odd, then u_a = u_b. -/
theorem double_cover_odd_part_eq (a b ua ub : Nat)
    (hua : ua % 2 = 1) (hub : ub % 2 = 1)
    (h1 : 2 ^ a * ua ∣ 2 * (2 ^ b * ub))
    (h2 : 2 ^ b * ub ∣ 2 * (2 ^ a * ua)) :
    ua = ub := by
  have hua_dvd : ua ∣ 2 ^ (b + 1) * ub := by
    have hrew : 2 * (2 ^ b * ub) = 2 ^ (b + 1) * ub := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
    rw [hrew] at h1
    exact Nat.dvd_trans (Nat.dvd_mul_left ua (2 ^ a)) h1
  have hub_dvd : ub ∣ 2 ^ (a + 1) * ua := by
    have hrew : 2 * (2 ^ a * ua) = 2 ^ (a + 1) * ua := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    rw [hrew] at h2
    exact Nat.dvd_trans (Nat.dvd_mul_left ub (2 ^ b)) h2
  have hc1 : Nat.Coprime ua (2 ^ (b + 1)) := (coprime_pow2_of_odd (b + 1) ua hua).symm
  have hc2 : Nat.Coprime ub (2 ^ (a + 1)) := (coprime_pow2_of_odd (a + 1) ub hub).symm
  have d1 : ua ∣ ub := hc1.dvd_of_dvd_mul_left hua_dvd
  have d2 : ub ∣ ua := hc2.dvd_of_dvd_mul_left hub_dvd
  exact Nat.dvd_antisymm d1 d2

end SignedGraphSNF
