import Mathlib

/-- The length-`n` factor beginning at index `i` of a one-sided infinite word. -/
def ReflectionComplexity.factor {A : Type*} (x : ℕ → A) (n i : ℕ) : Fin n → A :=
  fun k => x (i + k)

/-- The distinct length-`n` factors that occur in the word. -/
noncomputable def ReflectionComplexity.factors {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) :
    Finset (Fin n → A) := by
  classical
  exact Finset.univ.filter fun w => ∃ i, w = ReflectionComplexity.factor x n i

/-- Reflection equivalence of finite words of a given length. -/
def ReflectionComplexity.reflectivelyEquivalent {A : Type*} {n : ℕ} (u v : Fin n → A) : Prop :=
  v = u ∨ v = u ∘ Fin.rev

/-- Count reflection classes among the occurring factors. -/
noncomputable def ReflectionComplexity.reflectionComplexity {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) : ℕ :=
  Nat.card (Quot (fun u v : ↥(ReflectionComplexity.factors x n) => ReflectionComplexity.reflectivelyEquivalent u.val v.val))

/-- The word repeats with a positive period from a finite starting position onward. -/
def ReflectionComplexity.EventuallyPeriodicWord {A : Type*} (x : ℕ → A) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ i : ℕ, N ≤ i → x (i + p) = x i

/-- Allouche et al., Conjecture 27 (arXiv:2406.09302v4), including length zero. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type) [Fintype A] (x : ℕ → A),
    (∃ n : ℕ,
      ReflectionComplexity.reflectionComplexity x n =
        ReflectionComplexity.reflectionComplexity x (n + 2)) ↔
      ReflectionComplexity.EventuallyPeriodicWord x
