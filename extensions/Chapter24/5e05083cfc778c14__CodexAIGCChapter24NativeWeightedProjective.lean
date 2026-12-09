import CannasHarness.CodexAIGCChapter24NativeWeightedNormalization
import Mathlib.GroupTheory.GroupAction.Defs

/-! The actual negative weighted level modulo the actual circle is
homeomorphic to the quotient of the nonzero complex coordinate space
by invertible weighted complex scalar multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

open Set Metric
open scoped Topology

namespace CannasHarness.Smooth.Ch24WeightedProjective

variable {ι : Type*} (k : ι → ℕ)

@[reducible] def weightedComplexAction : MulAction ℂˣ (WeightedRaw ι) where
  smul g z := ⟨weightedScale k (g : ℂ) z.val,weightedScale_ne_zero k g.ne_zero z.property⟩
  one_smul z := Subtype.ext (weightedScale_one k z.val)
  mul_smul a b z := Subtype.ext (weightedScale_mul k (a : ℂ) (b : ℂ) z.val)

def weightedComplexRel : Setoid (WeightedRaw ι) :=
  letI := weightedComplexAction k
  MulAction.orbitRel ℂˣ (WeightedRaw ι)

/-- Genuine weighted homogeneous projective space, using the quotient
topology of the nonzero complex-scalar orbits, not the name of a level
quotient and not a decorative algebraic predicate. -/
abbrev WeightedProjective := Quotient (weightedComplexRel k)

theorem weightedComplexRel_iff {x y : WeightedRaw ι} :
    weightedComplexRel k x y ↔ ∃ a : ℂˣ, weightedScale k (a : ℂ) y.val = x.val := by
  letI := weightedComplexAction k
  change MulAction.orbitRel ℂˣ (WeightedRaw ι) x y ↔ _
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  exact ⟨fun ⟨a,h⟩ ↦ ⟨a,congrArg Subtype.val h⟩,fun ⟨a,h⟩ ↦ ⟨a,Subtype.ext h⟩⟩

variable [Fintype ι]

@[reducible] def weightedCircleAction (ξ : ℝ) : MulAction Circle (WeightedMomentLevel k ξ) where
  smul g z := ⟨weightedScale k (g : ℂ) z.val,by
    have h := weightedEnergy_phase k (g : ℂ) g.norm_coe z.val
    exact ((congrArg (fun e : ℝ ↦ -e / 2) h)).trans z.property⟩
  one_smul z := Subtype.ext (weightedScale_one k z.val)
  mul_smul a b z := Subtype.ext (weightedScale_mul k (a : ℂ) (b : ℂ) z.val)

def weightedCircleRel (ξ : ℝ) : Setoid (WeightedMomentLevel k ξ) :=
  letI := weightedCircleAction k ξ
  MulAction.orbitRel Circle (WeightedMomentLevel k ξ)

/-- The actual weighted negative moment level quotient. -/
abbrev WeightedReducedLevel (ξ : ℝ) := Quotient (weightedCircleRel k ξ)

theorem weightedCircleRel_iff {ξ : ℝ} {x y : WeightedMomentLevel k ξ} :
    weightedCircleRel k ξ x y ↔ ∃ a : Circle, weightedScale k (a : ℂ) y.val = x.val := by
  letI := weightedCircleAction k ξ
  change MulAction.orbitRel Circle (WeightedMomentLevel k ξ) x y ↔ _
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  exact ⟨fun ⟨a,h⟩ ↦ ⟨a,congrArg Subtype.val h⟩,fun ⟨a,h⟩ ↦ ⟨a,Subtype.ext h⟩⟩

variable (hk : ∀ i, 0 < k i) {ξ : ℝ} (hξ : ξ < 0)

include hk hξ in
/-- If two points on the fixed negative level are connected by an
invertible complex scalar, its norm is forced to be one. This is the
actual comparison of the two equivalence relations. -/
theorem weightedComplexScale_norm_one_of_level {x y : WeightedMomentLevel k ξ}
    {a : ℂ} (h : weightedScale k a y.val = x.val) :
    ‖a‖ = 1 := by
  have hE : weightedEnergy k (weightedScale k (‖a‖ : ℂ) y.val) =
      weightedEnergy k (weightedScale k (1 : ℂ) y.val) := by
    calc
      weightedEnergy k (weightedScale k (‖a‖ : ℂ) y.val) =
          weightedEnergy k (weightedScale k a y.val) := by
            rw [weightedEnergy_realScale k (norm_nonneg a), weightedEnergy_scale]
      _ = weightedEnergy k x.val := congrArg (weightedEnergy k) h
      _ = weightedEnergy k y.val := ((weightedMoment_energy_iff k x.val ξ).mp x.property).trans
        ((weightedMoment_energy_iff k y.val ξ).mp y.property).symm
      _ = weightedEnergy k (weightedScale k (1 : ℂ) y.val) := by rw [weightedScale_one]
  have hinj := (weightedEnergy_strictMonoOn k hk (weightedMomentLevel_ne_zero k hξ y)).injOn
    (norm_nonneg a : ‖a‖ ∈ Ici 0) (mem_Ici.mpr zero_le_one : (1 : ℝ) ∈ Ici 0)
  apply hinj
  simpa only [Complex.ofReal_one] using hE

include hk in
theorem weightedLevel_complexRel_iff_circleRel {x y : WeightedMomentLevel k ξ} :
    weightedComplexRel k (weightedLevelInclusion k hξ x) (weightedLevelInclusion k hξ y) ↔
      weightedCircleRel k ξ x y := by
  rw [weightedComplexRel_iff,weightedCircleRel_iff]
  constructor
  · rintro ⟨a,h⟩
    let g : Circle := ⟨(a : ℂ),mem_sphere_zero_iff_norm.2
      (weightedComplexScale_norm_one_of_level k hk hξ h)⟩
    exact ⟨g,h⟩
  · rintro ⟨a,h⟩
    exact ⟨Circle.toUnits a,h⟩

/-- Normalization never changes the genuine projective class. -/
theorem weightedNormalize_same_complexOrbit (z : WeightedRaw ι) :
    weightedComplexRel k (weightedLevelInclusion k hξ (weightedNormalize k hk hξ z)) z := by
  let r := weightedRadius k hk (weightedMoment_targetPos hξ) z
  have hr : 0 < r := (weightedRadius_spec k hk (weightedMoment_targetPos hξ) z).1
  have hr' : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  exact (weightedComplexRel_iff k).mpr ⟨Units.mk0 (r : ℂ) hr',rfl⟩

include hk in
theorem weightedLevelInclusion_related (x y : WeightedMomentLevel k ξ)
    (h : weightedCircleRel k ξ x y) :
    weightedComplexRel k (weightedLevelInclusion k hξ x) (weightedLevelInclusion k hξ y) :=
  (weightedLevel_complexRel_iff_circleRel k hk hξ).mpr h

theorem weightedNormalize_related (x y : WeightedRaw ι) (h : weightedComplexRel k x y) :
    weightedCircleRel k ξ (weightedNormalize k hk hξ x) (weightedNormalize k hk hξ y) := by
  let S := weightedComplexRel k
  apply (weightedLevel_complexRel_iff_circleRel k hk hξ).mp
  exact S.trans (weightedNormalize_same_complexOrbit k hk hξ x)
    (S.trans h (S.symm (weightedNormalize_same_complexOrbit k hk hξ y)))

/-- The actual quotient-level homeomorphism, with inverse given by
continuous weighted normalization. -/
def weightedReducedLevel_homeomorph (hk : ∀ i, 0 < k i) (hξ : ξ < 0) :
    WeightedReducedLevel k ξ ≃ₜ WeightedProjective k where
  toFun := Quotient.map' (weightedLevelInclusion k hξ) (weightedLevelInclusion_related k hk hξ)
  invFun := Quotient.map' (weightedNormalize k hk hξ) (weightedNormalize_related k hk hξ)
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun x ↦ ?_)
    exact congrArg (Quotient.mk (weightedCircleRel k ξ)) (weightedNormalize_level k hk hξ x)
  right_inv := by
    intro q
    refine Quotient.inductionOn q (fun x ↦ ?_)
    exact Quotient.sound (weightedNormalize_same_complexOrbit k hk hξ x)
  continuous_toFun := (weightedLevelInclusion_continuous k hξ).quotient_map' _
  continuous_invFun := (weightedNormalize_continuous k hk hξ).quotient_map' _

theorem weightedReducedLevel_homeomorph_mk (x : WeightedMomentLevel k ξ) :
    weightedReducedLevel_homeomorph k hk hξ (Quotient.mk (weightedCircleRel k ξ) x) =
      Quotient.mk (weightedComplexRel k) (weightedLevelInclusion k hξ x) := rfl

theorem weightedReducedLevel_homeomorph_symm_mk (z : WeightedRaw ι) :
    (weightedReducedLevel_homeomorph k hk hξ).symm (Quotient.mk (weightedComplexRel k) z) =
      Quotient.mk (weightedCircleRel k ξ) (weightedNormalize k hk hξ z) := rfl

end CannasHarness.Smooth.Ch24WeightedProjective
