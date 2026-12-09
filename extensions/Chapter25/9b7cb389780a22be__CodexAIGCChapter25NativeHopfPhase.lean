import CannasHarness.CodexAIGCChapter25NativeHopfAffine

/-! The actual pivot phase is a smooth circle coordinate on the
entire open inverse image of the projective affine chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology

/-- Complex phase with values in Mathlib's actual unit circle. -/
def unitPhase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ),mem_sphere_zero_iff_norm.2 (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)])⟩

theorem unitPhase_coe (z : ℂ) (hz : z ≠ 0) :
    (unitPhase z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

theorem unitPhase_posReal (a : ℝ) (ha : 0 < a) :
    unitPhase (a : ℂ) (Complex.ofReal_ne_zero.mpr ha.ne') = 1 := by
  apply Circle.ext
  rw [unitPhase_coe,Circle.coe_one,Complex.norm_real,Real.norm_of_nonneg ha.le,
    div_self (Complex.ofReal_ne_zero.mpr ha.ne')]

theorem unitPhase_mul_circle (g : Circle) (z : ℂ) (hz : z ≠ 0) :
    unitPhase ((g : ℂ) * z) (mul_ne_zero g.coe_ne_zero hz) = g * unitPhase z hz := by
  apply Circle.ext
  rw [unitPhase_coe,Circle.coe_mul,unitPhase_coe,norm_mul,g.norm_coe,one_mul,mul_div_assoc]

variable (n : ℕ)
local notation "S" => ReebUnitSphere n
local notation "A" => ReebSphereAmbient n
local notation "Iₛ" => 𝓡 (2*n+1)
local notation "I𝕔" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance dimSphereHopfPhase : Fact (Module.finrank ℝ A = (2*n+1)+1) := ⟨by simp⟩
local instance dimCircleHopfPhase : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩
@[reducible] def hopfComplexInv : ContMDiffInv₀ 𝓘(ℝ,ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _ hx := (contDiffAt_inv ℝ hx).contMDiffAt
@[reducible] def hopfComplexMul : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ where
  contMDiff_mul := ((contDiff_mul : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1 * z.2)).contMDiff).comp
    (contMDiff_fst.prodMk_space contMDiff_snd)
attribute [local instance] hopfComplexInv hopfComplexMul

/-- The actual affine-open inverse image on the total sphere. Its
smooth structure is the native open-submanifold instance. -/
def hopfTotalOpen (i : Fin (n+1)) : Opens S :=
  ⟨{p | complexCoordinates n p.val i ≠ 0},
    isOpen_ne_fun ((continuous_apply i).comp ((complexCoordinates_continuous n).comp
      continuous_subtype_val)) continuous_const⟩

theorem hopfTotalOpen_eq_preimage (i : Fin (n+1)) :
    (hopfTotalOpen n i : Set S) = (hopfProjectivization n) ⁻¹' hopfAffineDomain n i :=
  Set.ext (fun p ↦ (hopfAffineDomain_proj n i p).symm)

theorem hopfPivot_contMDiff (i : Fin (n+1)) :
    ContMDiff Iₛ I𝕔 ∞ (fun p : S ↦ complexCoordinates n p.val i) := by
  have h : ContMDiff Iₛ 𝓘(ℝ,A) ∞ ((↑) : S → A) := contMDiff_coe_sphere
  have hx := (EuclideanSpace.proj (sphereXIndex n i)).contDiff.contMDiff.comp h
  have hy := (EuclideanSpace.proj (sphereYIndex n i)).contDiff.contMDiff.comp h
  exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
    (hx.prodMk_space hy)

def hopfPhase (i : Fin (n+1)) (p : hopfTotalOpen n i) : Circle :=
  unitPhase (complexCoordinates n p.val.val i) p.property

theorem hopfPhase_contMDiff (i : Fin (n+1)) :
    ContMDiff Iₛ (𝓡 1) ∞ (hopfPhase n i) := by
  let f := fun p : hopfTotalOpen n i ↦ complexCoordinates n p.val.val i
  have hf : ContMDiff Iₛ I𝕔 ∞ f :=
    (hopfPivot_contMDiff n i).comp contMDiff_subtype_val
  have hn : ContMDiff Iₛ Iᵣ ∞ (fun p : hopfTotalOpen n i ↦ ‖f p‖) := by
    intro p
    exact (contDiffAt_norm ℝ (show f p ≠ 0 from p.property)).contMDiffAt.comp p (hf p)
  have hc : ContMDiff Iₛ I𝕔 ∞ (fun p : hopfTotalOpen n i ↦ (‖f p‖ : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hn
  have hd := hf.div₀ hc (fun p ↦ Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (show f p ≠ 0 from p.property)))
  exact hd.codRestrict_sphere (fun p ↦ (hopfPhase n i p).property)

/-- The original action preserves the actual domain, not just its
quotient representation. -/
def hopfScaleOnOpen (i : Fin (n+1)) (g : Circle) (p : hopfTotalOpen n i) : hopfTotalOpen n i :=
  ⟨hopfCircleScale n g p.val,by
    change complexCoordinates n (hopfCircleScale n g p.val).val i ≠ 0
    rw [hopfCircleScale_coords]
    exact mul_ne_zero g.coe_ne_zero p.property⟩

theorem hopfPhase_scale (i : Fin (n+1)) (g : Circle) (p : hopfTotalOpen n i) :
    hopfPhase n i (hopfScaleOnOpen n i g p) = g * hopfPhase n i p := by
  apply Circle.ext
  simp only [hopfPhase,unitPhase_coe,Circle.coe_mul]
  let v := complexCoordinates n p.val.val i
  let w := complexCoordinates n (hopfCircleScale n g p.val).val i
  change w / (‖w‖ : ℂ) = (g : ℂ) * (v / (‖v‖ : ℂ))
  have h : w = (g : ℂ) * v := congrFun (hopfCircleScale_coords n g p.val) i
  rw [h,norm_mul,g.norm_coe,one_mul,mul_div_assoc]

/-- The smooth unit section of the chart starts at phase one. -/
def hopfSectionOnOpen (i : Fin (n+1)) (z : HopfAffine n) : hopfTotalOpen n i :=
  ⟨hopfAffineSection n i z,by
    change complexCoordinates n (hopfAffineSection n i z).val i ≠ 0
    obtain ⟨a,ha,he⟩ := hopfAffineSection_pivot n i z
    rw [he]
    exact Complex.ofReal_ne_zero.mpr ha.ne'⟩

theorem hopfPhase_section (i : Fin (n+1)) (z : HopfAffine n) :
    hopfPhase n i (hopfSectionOnOpen n i z) = 1 := by
  obtain ⟨a,ha,he⟩ := hopfAffineSection_pivot n i z
  apply Circle.ext
  change (hopfPhase n i (hopfSectionOnOpen n i z) : ℂ) = (1 : ℂ)
  simp only [hopfPhase,unitPhase_coe]
  let w := complexCoordinates n (hopfAffineSection n i z).val i
  change w / (‖w‖ : ℂ) = 1
  have hew : w = (a : ℂ) := he
  rw [hew,Complex.norm_real,Real.norm_of_nonneg ha.le,
    div_self (Complex.ofReal_ne_zero.mpr ha.ne')]

/-- The actual affine ratio coordinate on the sphere chart is
smooth in the native open-submanifold structure. -/
theorem hopfRatio_contMDiff (i : Fin (n+1)) :
    ContMDiff Iₛ 𝓘(ℝ,HopfAffine n) ∞
      (fun p : hopfTotalOpen n i ↦ hopfAffineRatios n i (complexCoordinates n p.val.val)) := by
  apply contMDiff_pi_space.2
  intro j
  have h₁ := (hopfPivot_contMDiff n (i.succAbove j)).comp
    (contMDiff_subtype_val (U := hopfTotalOpen n i) (I := Iₛ) (n := ∞))
  have h₂ := (hopfPivot_contMDiff n i).comp
    (contMDiff_subtype_val (U := hopfTotalOpen n i) (I := Iₛ) (n := ∞))
  exact h₁.div₀ h₂ (fun p ↦ p.property)

end CannasHarness.Smooth.Ch25Hopf
