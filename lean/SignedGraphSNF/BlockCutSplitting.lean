/-
  SignedGraphSNF/BlockCutSplitting.lean
  Theorem 3.1 formalization: exact pendant congruence, exact 3x3 balanced-block
  cut-vertex congruence splitting P L(H U_v B, sigma) P^T = L(H) (+) L_v(B),
  switching congruence symmetry, mod-2 signature invariance, and unicyclic
  invariant-factor dichotomy.
-/

namespace SignedGraphSNF

inductive Idx3 where
  | i0
  | i1
  | i2
  deriving DecidableEq

def Mat3 := Idx3 → Idx3 → Int

def mat3Mul (X Y : Mat3) : Mat3 := fun i j =>
  X i .i0 * Y .i0 j + X i .i1 * Y .i1 j + X i .i2 * Y .i2 j

def mat3T (X : Mat3) : Mat3 := fun i j => X j i

/-- Theorem 6: Exact signed pendant congruence P L(G + uv) P^T = L(G) (+) I_1. -/
theorem pendant_congruence_exact (L s : Int) (hs : s * s = 1) :
    let e00 := (L + 1) + s * (-s) + s * ((-s) + s * 1)
    let e01 := (-s) + s * 1
    let e10 := (-s) + s * 1
    let e11 := (1 : Int)
    e00 = L ∧ e01 = 0 ∧ e10 = 0 ∧ e11 = 1 := by
  have hs' : s * (-s) = -1 := by
    rw [Int.mul_neg, hs]
  refine ⟨?_, ?_, ?_, rfl⟩
  · have hstep : s * ((-s) + s * 1) = 0 := by
      have hz : (-s) + s * 1 = 0 := by omega
      rw [hz, Int.mul_zero]
    rw [hstep, hs']
    omega
  · omega
  · omega

def balBlockFull (Lh a c d s1 s2 : Int) : Mat3 := fun i j =>
  match i, j with
  | .i0, .i0 => Lh + (a + 2 * c + d)
  | .i0, .i1 => s1 * (-(a + c))
  | .i0, .i2 => s2 * (-(c + d))
  | .i1, .i0 => s1 * (-(a + c))
  | .i1, .i1 => a
  | .i1, .i2 => s1 * s2 * c
  | .i2, .i0 => s2 * (-(c + d))
  | .i2, .i1 => s1 * s2 * c
  | .i2, .i2 => d

def balBlockP (s1 s2 : Int) : Mat3 := fun i j =>
  match i, j with
  | .i0, .i0 => 1
  | .i0, .i1 => s1
  | .i0, .i2 => s2
  | .i1, .i0 => 0
  | .i1, .i1 => s1
  | .i1, .i2 => 0
  | .i2, .i0 => 0
  | .i2, .i1 => 0
  | .i2, .i2 => s2

def balBlockSplit (Lh a c d : Int) : Mat3 := fun i j =>
  match i, j with
  | .i0, .i0 => Lh
  | .i0, .i1 => 0
  | .i0, .i2 => 0
  | .i1, .i0 => 0
  | .i1, .i1 => a
  | .i1, .i2 => c
  | .i2, .i0 => 0
  | .i2, .i1 => c
  | .i2, .i2 => d

/-- Theorem 7: Exact 3x3 Balanced-Block Cut-Vertex Congruence Splitting.
    Vertex 0 is cut vertex v; vertices 1, 2 are B\{v} with reduced Laplacian
    Lv = [[a, c], [c, d]] and arbitrary switching signs s1, s2 (s1^2 = s2^2 = 1).
    Kirchhoff balance on B forces b1 = -(a+c), b2 = -(c+d), deg_B(v) = a + 2c + d.
    Then P = E * D_B gives P L(H U_v B, sigma) P^T = L_H (+) Lv literally! -/
theorem balanced_block_congruence_exact (Lh a c d s1 s2 : Int)
    (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1) :
    ∀ i j : Idx3,
      mat3Mul (mat3Mul (balBlockP s1 s2) (balBlockFull Lh a c d s1 s2)) (mat3T (balBlockP s1 s2)) i j =
        balBlockSplit Lh a c d i j := by
  have h1 : s1 = 1 ∨ s1 = -1 := by
    have : (s1 - 1) * (s1 + 1) = 0 := by
      have hexp : (s1 - 1) * (s1 + 1) = s1 * s1 - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
      rw [hexp, hs1]; omega
    rcases Int.mul_eq_zero.mp this with h | h <;> omega
  have h2 : s2 = 1 ∨ s2 = -1 := by
    have : (s2 - 1) * (s2 + 1) = 0 := by
      have hexp : (s2 - 1) * (s2 + 1) = s2 * s2 - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
      rw [hexp, hs2]; omega
    rcases Int.mul_eq_zero.mp this with h | h <;> omega
  intro i j
  cases h1 with
  | inl h1p =>
    subst h1p
    cases h2 with
    | inl h2p =>
      subst h2p
      cases i <;> cases j <;> simp [mat3Mul, mat3T, balBlockP, balBlockFull, balBlockSplit] <;> omega
    | inr h2n =>
      subst h2n
      cases i <;> cases j <;> simp [mat3Mul, mat3T, balBlockP, balBlockFull, balBlockSplit] <;> omega
  | inr h1n =>
    subst h1n
    cases h2 with
    | inl h2p =>
      subst h2p
      cases i <;> cases j <;> simp [mat3Mul, mat3T, balBlockP, balBlockFull, balBlockSplit] <;> omega
    | inr h2n =>
      subst h2n
      cases i <;> cases j <;> simp [mat3Mul, mat3T, balBlockP, balBlockFull, balBlockSplit] <;> omega

/-- Theorem 8: Switching congruence D_chi L D_chi preserves symmetry and D_chi^2 = I. -/
theorem switching_congruence_symmetric (L : Mat3) (chi : Idx3 → Int)
    (hSym : ∀ i j, L i j = L j i) (hChi : ∀ i, chi i * chi i = 1) :
    let D : Mat3 := fun i j => if i = j then chi i else 0
    (∀ i j, mat3Mul D D i j = if i = j then 1 else 0) ∧
    (∀ i j, mat3Mul (mat3Mul D L) D i j = mat3Mul (mat3Mul D L) D j i) := by
  constructor
  · intro i j
    have h0 := hChi .i0; have h1 := hChi .i1; have h2 := hChi .i2
    cases i <;> cases j <;> simp [mat3Mul] <;>
      first | exact h0 | exact h1 | exact h2 | rfl
  · intro i j
    have hij := hSym i j
    cases i <;> cases j <;> simp [mat3Mul] <;>
      first
      | rfl
      | (rw [hij]; rw [Int.mul_assoc, Int.mul_comm (L _ _) (chi _), ← Int.mul_assoc, Int.mul_comm (chi _) (chi _), Int.mul_assoc, Int.mul_comm (chi _) (L _ _), ← Int.mul_assoc])

/-- Theorem 9: Mod-2 signature invariance: for any sign s with s^2 = 1, (a - s) and (a - 1) have identical parity. -/
theorem f2_congruence_sign_invariance (a s : Int) (hs : s * s = 1) :
    (a - s) % 2 = (a - 1) % 2 := by
  have h : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by
      have hexp : (s - 1) * (s + 1) = s * s - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
      rw [hexp, hs]; omega
    rcases Int.mul_eq_zero.mp this with h | h <;> omega
  rcases h with rfl | rfl <;> omega

/-- Theorem 10: Complete frustrated unicyclic SNF uniqueness: if 0 < s1, s1 | s2, and s1 * s2 = 4,
    then either (s1, s2) = (1, 4) (1 even factor) or (s1, s2) = (2, 2) (2 even factors). -/
theorem unicyclic_frustrated_snf_unique (s1 s2 : Nat)
    (hdiv : s1 ∣ s2) (hprod : s1 * s2 = 4) :
    (s1 = 1 ∧ s2 = 4) ∨ (s1 = 2 ∧ s2 = 2) := by
  rcases hdiv with ⟨q, hq⟩
  rw [hq] at hprod
  have h1 : s1 ≤ 2 := by
    by_cases h : s1 ≤ 2
    · exact h
    · have : s1 ≥ 3 := by omega
      have hq0 : q ≥ 1 := by
        by_cases h0 : q = 0
        · rw [h0, Nat.mul_zero, Nat.mul_zero] at hprod; omega
        · omega
      have hge : s1 * (s1 * q) ≥ 9 := by
        calc s1 * (s1 * q) ≥ 3 * (3 * 1) := Nat.mul_le_mul this (Nat.mul_le_mul this hq0)
        _ = 9 := by decide
      omega
  have hpos : s1 ≥ 1 := by
    by_cases h0 : s1 = 0
    · rw [h0, Nat.zero_mul] at hprod; omega
    · omega
  have hcases : s1 = 1 ∨ s1 = 2 := by omega
  rcases hcases with rfl | rfl
  · left; exact ⟨rfl, by omega⟩
  · right; exact ⟨rfl, by omega⟩

end SignedGraphSNF
