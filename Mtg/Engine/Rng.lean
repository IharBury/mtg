/-!
# Deterministic RNG

A tiny xorshift64 generator used to shuffle libraries (CR 103.3) without
`IO`, so games are reproducible from a seed.
-/

namespace Mtg.Engine

structure Rng where
  state : UInt64
deriving Repr, Inhabited, BEq

namespace Rng

/-- Zero is a fixed point of xorshift, so replace it with an odd constant. -/
def ofSeed (seed : UInt64) : Rng :=
  { state := if seed == 0 then 0x9E3779B97F4A7C15 else seed }

theorem ofSeed_ne_zero (seed : UInt64) : (ofSeed seed).state ≠ 0 := by
  unfold ofSeed
  by_cases h : seed = 0
  · subst h
    decide
  · have hbeq : (seed == 0) = false := beq_false_of_ne h
    simp [hbeq, h]

private theorem xor_shiftLeft_ne_zero {x : BitVec 64} {k : Nat} (hk : 0 < k) (hx : x ≠ 0) :
    x ^^^ (x <<< k) ≠ 0 := by
  intro hzero
  apply hx
  have heq : x = x <<< k := BitVec.xor_eq_zero_iff.mp hzero
  have hiter : ∀ n : Nat, x = x <<< (n * k) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc
        x = x <<< k := heq
        _ = (x <<< (m * k)) <<< k := by rw [← ih]
        _ = x <<< (m * k + k) := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_shiftLeft]
          by_cases h1 : i < k
          · have h2 : i < m * k + k := by omega
            simp [h1, h2]
          · by_cases h2 : i - k < m * k
            · have h3 : i < m * k + k := by omega
              simp [h1, h2, h3]
            · have h3 : ¬ i < m * k + k := by omega
              have hik : i - k < 64 := by omega
              have hsub : i - k - m * k = i - (m * k + k) := by omega
              simp [hi, hik, h1, h2, h3, hsub]
        _ = x <<< ((m + 1) * k) := by rw [Nat.succ_mul]
  have h64 : 64 ≤ 64 * k := by
    have : 64 * 1 ≤ 64 * k := Nat.mul_le_mul_left 64 hk
    omega
  rw [hiter 64]
  exact BitVec.shiftLeft_eq_zero h64

private theorem xor_ushiftRight_ne_zero {x : BitVec 64} {k : Nat} (hk : 0 < k) (hx : x ≠ 0) :
    x ^^^ (x >>> k) ≠ 0 := by
  intro hzero
  apply hx
  have heq : x = x >>> k := BitVec.xor_eq_zero_iff.mp hzero
  have hiter : ∀ n : Nat, x = x >>> (n * k) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc
        x = x >>> k := heq
        _ = (x >>> (m * k)) >>> k := by rw [← ih]
        _ = x >>> (m * k + k) := by
          apply BitVec.eq_of_getLsbD_eq
          intro i _
          simp only [BitVec.getLsbD_ushiftRight]
          have hadd : m * k + (k + i) = (m * k + k) + i := by omega
          rw [hadd]
        _ = x >>> ((m + 1) * k) := by rw [Nat.succ_mul]
  have h64 : 64 ≤ 64 * k := by
    have : 64 * 1 ≤ 64 * k := Nat.mul_le_mul_left 64 hk
    omega
  rw [hiter 64]
  exact BitVec.ushiftRight_eq_zero h64

def next (self : Rng) (h : self.state ≠ 0) : Rng × UInt64 :=
  let _ := h
  let x := self.state ^^^ (self.state <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  ({ state := x }, x)

theorem next_ne_zero (self : Rng) (h : self.state ≠ 0) : (self.next h).1.state ≠ 0 := by
  unfold next
  dsimp only
  have h0 : self.state.toBitVec ≠ 0 := by
    intro hbv
    apply h
    exact UInt64.toBitVec_inj.mp hbv
  have h1 : (self.state ^^^ (self.state <<< 13)).toBitVec ≠ 0 := by
    rw [UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft]
    simpa using xor_shiftLeft_ne_zero (k := 13) (by decide) h0
  have h2 : ((self.state ^^^ (self.state <<< 13)) ^^^
      ((self.state ^^^ (self.state <<< 13)) >>> 7)).toBitVec ≠ 0 := by
    rw [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight]
    simpa using xor_ushiftRight_ne_zero (k := 7) (by decide) h1
  have h3 : (((self.state ^^^ (self.state <<< 13)) ^^^
      ((self.state ^^^ (self.state <<< 13)) >>> 7)) ^^^
      (((self.state ^^^ (self.state <<< 13)) ^^^
      ((self.state ^^^ (self.state <<< 13)) >>> 7)) <<< 17)).toBitVec ≠ 0 := by
    rw [UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft]
    simpa using xor_shiftLeft_ne_zero (k := 17) (by decide) h2
  intro hzero
  apply h3
  exact congrArg UInt64.toBitVec hzero

/-- Tail-recursive Fisher–Yates shuffle loop over indices `i .. a.size - 2`
using bounds-proven `Array.swap`. -/
def shuffleLoop {α : Type _} (rng : Rng) (hrng : rng.state ≠ 0)
    (a : Array α) (i : Nat) : Rng × Array α :=
  if hi : i + 1 < a.size then
    let nextRes := rng.next hrng
    let remaining := a.size - i
    let j := i + (nextRes.2.toNat % remaining)
    have hj : j < a.size := by
      have hrem : 0 < remaining := by omega
      have hmod : nextRes.2.toNat % remaining < remaining := Nat.mod_lt _ hrem
      omega
    let a' := a.swap i j (by omega) hj
    shuffleLoop nextRes.1 (next_ne_zero rng hrng) a' (i + 1)
  else
    (rng, a)
termination_by a.size - i
decreasing_by
  simp only [Array.size_swap]
  omega

theorem shuffleLoop_ne_zero {α : Type _} (rng : Rng) (hrng : rng.state ≠ 0)
    (a : Array α) (i : Nat) : (shuffleLoop rng hrng a i).1.state ≠ 0 := by
  unfold shuffleLoop
  split
  · next hi =>
    exact shuffleLoop_ne_zero _ (next_ne_zero rng hrng) _ (i + 1)
  · exact hrng
termination_by a.size - i
decreasing_by
  simp only [Array.size_swap]
  omega

theorem shuffleLoop_size {α : Type _} (rng : Rng) (hrng : rng.state ≠ 0)
    (a : Array α) (i : Nat) : (shuffleLoop rng hrng a i).2.size = a.size := by
  unfold shuffleLoop
  split
  · next hi =>
    rw [shuffleLoop_size _ (next_ne_zero rng hrng) _ (i + 1), Array.size_swap]
  · rfl
termination_by a.size - i
decreasing_by
  simp only [Array.size_swap]
  omega

/-- Fisher–Yates shuffle. Index 0 is the bottom of a library; the last index is the top. -/
def shuffle {α : Type _} (self : Rng) (h : self.state ≠ 0) (arr : Array α) : Rng × Array α :=
  if arr.size ≤ 1 then
    (self, arr)
  else
    shuffleLoop self h arr 0

theorem shuffle_ne_zero {α : Type _} (self : Rng) (h : self.state ≠ 0) (arr : Array α) :
    (self.shuffle h arr).1.state ≠ 0 := by
  unfold shuffle
  split
  · exact h
  · exact shuffleLoop_ne_zero self h arr 0

theorem shuffle_size {α : Type _} (self : Rng) (h : self.state ≠ 0) (arr : Array α) :
    (self.shuffle h arr).2.size = arr.size := by
  unfold shuffle
  split
  · rfl
  · exact shuffleLoop_size self h arr 0

end Rng

end Mtg.Engine
