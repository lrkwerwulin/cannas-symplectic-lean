import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! The ordinary solvable radical: the supremum of the actual real
bracket-invariant subspaces whose ordinary derived series becomes zero. -/

namespace CannasHarness.Smooth.Ch26LieProduct

open Set

variable {A B : Type*} [LieRing A] [LieAlgebra ℝ A] [LieRing B] [LieAlgebra ℝ B]

def IsBracketIdeal (I : Submodule ℝ A) : Prop :=
  ∀ a b : A, b ∈ I → ⁅a,b⁆ ∈ I

def derivedSpan (I : Submodule ℝ A) : Submodule ℝ A :=
  Submodule.span ℝ (range (fun ab : I × I => ⁅(ab.1 : A),(ab.2 : A)⁆))

def derivedIter : ℕ → Submodule ℝ A → Submodule ℝ A
  | 0, I => I
  | k+1, I => derivedIter k (derivedSpan I)

def IsSolvableIdeal (I : Submodule ℝ A) : Prop :=
  IsBracketIdeal I ∧ ∃ k, derivedIter k I = ⊥

def solvableRadical (A : Type*) [LieRing A] [LieAlgebra ℝ A] : Submodule ℝ A :=
  sSup {I | IsSolvableIdeal I}

def bracketSpan (A : Type*) [LieRing A] [LieAlgebra ℝ A] : Submodule ℝ A :=
  Submodule.span ℝ (range (fun ab : A × A => ⁅ab.1,ab.2⁆))

theorem ideal_le_radical {I : Submodule ℝ A} (hI : IsSolvableIdeal I) :
    I ≤ solvableRadical A := le_sSup hI

theorem solvableRadical_eq_bot_iff :
    solvableRadical A = ⊥ ↔ ∀ I : Submodule ℝ A, IsSolvableIdeal I → I = ⊥ := by
  constructor
  · intro h I hI
    apply eq_bot_iff.mpr
    rw [← h]
    exact ideal_le_radical hI
  · intro h
    exact eq_bot_iff.mpr (sSup_le fun I hI => le_of_eq (h I hI))

theorem derivedSpan_top : derivedSpan (⊤ : Submodule ℝ A) = bracketSpan A := by
  unfold derivedSpan bracketSpan
  congr 1
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨(a,b),rfl⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨(⟨a,Submodule.mem_top⟩,⟨b,Submodule.mem_top⟩),rfl⟩

/-- No completeness, finite dimension, or Lie-group hypotheses are used
for the behavior of the literal derived series under its actual images. -/
theorem derivedSpan_map (f : A →ₗ⁅ℝ⁆ B) (I : Submodule ℝ A) :
    derivedSpan (I.map f.toLinearMap) = (derivedSpan I).map f.toLinearMap := by
  unfold derivedSpan
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨a',ha,eqa⟩ := Submodule.mem_map.mp a.2
    obtain ⟨b',hb,eqb⟩ := Submodule.mem_map.mp b.2
    refine ⟨⁅a',b'⁆,⟨(⟨a',ha⟩,⟨b',hb⟩),rfl⟩,?_⟩
    change f ⁅a',b'⁆ = ⁅(a : B),(b : B)⁆
    rw [f.map_lie,show f a' = (a : B) from eqa,show f b' = (b : B) from eqb]
  · rintro ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩
    exact ⟨(⟨f a,Submodule.mem_map.mpr ⟨a,a.2,rfl⟩⟩,
      ⟨f b,Submodule.mem_map.mpr ⟨b,b.2,rfl⟩⟩),by exact (f.map_lie a b).symm⟩

theorem derivedIter_map (f : A →ₗ⁅ℝ⁆ B) (I : Submodule ℝ A) (k : ℕ) :
    derivedIter k (I.map f.toLinearMap) = (derivedIter k I).map f.toLinearMap := by
  induction k generalizing I with
  | zero => rfl
  | succ k ih => rw [derivedIter,derivedIter,derivedSpan_map,ih]

theorem map_eventually_bot (f : A →ₗ⁅ℝ⁆ B) {I : Submodule ℝ A}
    (hI : ∃ k, derivedIter k I = ⊥) :
    ∃ k, derivedIter k (I.map f.toLinearMap) = ⊥ := by
  obtain ⟨k,hk⟩ := hI
  exact ⟨k,by rw [derivedIter_map,hk,Submodule.map_bot]⟩

theorem map_isIdeal_of_surjective (f : A →ₗ⁅ℝ⁆ B) (hf : Function.Surjective f)
    {I : Submodule ℝ A} (hI : IsBracketIdeal I) :
    IsBracketIdeal (I.map f.toLinearMap) := by
  intro a b hb
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hb
  exact Submodule.mem_map.mpr ⟨⁅x,y⁆,hI x y hy,f.map_lie x y⟩

theorem map_bracketSpan_of_surjective (f : A →ₗ⁅ℝ⁆ B) (hf : Function.Surjective f) :
    (bracketSpan A).map f.toLinearMap = bracketSpan B := by
  rw [← derivedSpan_top,← derivedSpan_map,
    Submodule.map_top,LinearMap.range_eq_top.mpr hf,derivedSpan_top]

#print axioms solvableRadical_eq_bot_iff
#print axioms derivedSpan_map
#print axioms map_eventually_bot
end CannasHarness.Smooth.Ch26LieProduct
