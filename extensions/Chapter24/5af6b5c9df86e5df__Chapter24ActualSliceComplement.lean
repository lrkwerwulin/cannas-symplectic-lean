import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.LinearAlgebra.Prod

/-! The actual continuous linear generator has a complementary
subspace, with literal forward sum and inverse decomposition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set

namespace CannasHarness.Smooth.Ch24ActualSliceComplement

variable {C K : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- Continuous readout of the actual generator component. -/
def sliceReadout (S : C →L[ℝ] K) : K →L[ℝ] C :=
  S.toLinearMap.leftInverse.toContinuousLinearMap

/-- Actual chosen complement inside the actual ambient tangent. -/
def actualSliceComplement (S : C →L[ℝ] K) : Submodule ℝ K :=
  (sliceReadout S).toLinearMap.ker

variable (S : C →L[ℝ] K)
local notation "R" => sliceReadout S
local notation "V" => actualSliceComplement S

omit [FiniteDimensional ℝ C] in
theorem actual_sliceReadout_left (hS : Injective S) (x : C) : R (S x) = x :=
  S.toLinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hS) x

/-- Literal vector sum of the generator and the included complement. -/
def actualSliceSum : (C × V) →L[ℝ] K :=
  (S.comp (ContinuousLinearMap.fst ℝ C V)) +
    ((V).subtypeL.comp (ContinuousLinearMap.snd ℝ C V))

local notation "B" => actualSliceSum S

omit [FiniteDimensional ℝ C] in
theorem actual_sliceSum_bijective (hS : Injective S) : Bijective B := by
  constructor
  · intro u v h
    have hR (z : C × V) : R (B z) = z.1 := by
      change R (S z.1 + (z.2 : K)) = z.1
      rw [map_add,actual_sliceReadout_left S hS]
      rw [show R (z.2 : K) = 0 from z.2.property,add_zero]
    have h₁ : u.1 = v.1 := (hR u).symm.trans ((congrArg R h).trans (hR v))
    have h₂ : (u.2 : K) = (v.2 : K) := by
      change S u.1 + (u.2 : K) = S v.1 + (v.2 : K) at h
      rw [h₁] at h
      exact add_left_cancel h
    exact Prod.ext h₁ (Subtype.ext h₂)
  · intro u
    let v : V := ⟨u - S (R u),by
      change R (u - S (R u)) = 0
      rw [map_sub,actual_sliceReadout_left S hS,sub_self]⟩
    refine ⟨(R u,v),?_⟩
    change S (R u) + (u - S (R u)) = u
    abel

/-- The actual continuous splitting, not an abstract dimension proxy. -/
def actualSliceSumEquiv (hS : Injective S) : (C × V) ≃L[ℝ] K :=
  (LinearEquiv.ofBijective (B).toLinearMap (actual_sliceSum_bijective S hS)).toContinuousLinearEquiv

theorem actual_sliceSumEquiv_apply (hS : Injective S) (x : C) (v : V) :
    actualSliceSumEquiv S hS (x,v) = S x + (v : K) := rfl

#print axioms actual_sliceReadout_left
#print axioms actual_sliceSum_bijective
#print axioms actual_sliceSumEquiv_apply
end CannasHarness.Smooth.Ch24ActualSliceComplement

