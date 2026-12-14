import CannasHarness.Chapter16ActualProjectiveVeroneseAtlasEmbedding

/-! Genuine graph-straightening ambient charts for the actual smooth conic.
These are explicit polynomial analytic coordinate changes of its two
original projective pivot charts; their common local model is w₁ = 0. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
noncomputable section
open Set Function Topology ChartedSpace IsManifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16ProjectiveVeronese
open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas
  Ch16ProjectiveLinearHyperplane
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel

def conicAffineStraighten (b : Bool) (w : V 2) : V 2 :=
  let x := w (veroneseLinearIndex b) / veroneseWeight
  ![x,w (veroneseSquareIndex b)-x^2]

def conicAffineUnstraighten (b : Bool) (w : V 2) : V 2 :=
  if b then ![w 1+(w 0)^2,veroneseWeight*w 0]
    else ![veroneseWeight*w 0,w 1+(w 0)^2]

@[simp] theorem conicAffineStraighten_first (b : Bool) (w : V 2) :
    conicAffineStraighten b w 0 = w (veroneseLinearIndex b) / veroneseWeight := rfl

@[simp] theorem conicAffineStraighten_second (b : Bool) (w : V 2) :
    conicAffineStraighten b w 1 =
      w (veroneseSquareIndex b)-(w (veroneseLinearIndex b)/veroneseWeight)^2 := rfl

theorem conicAffineUnstraighten_linear (b : Bool) (w : V 2) :
    conicAffineUnstraighten b w (veroneseLinearIndex b) = veroneseWeight * w 0 := by
  cases b <;> rfl

theorem conicAffineUnstraighten_square (b : Bool) (w : V 2) :
    conicAffineUnstraighten b w (veroneseSquareIndex b) = w 1+(w 0)^2 := by
  cases b <;> rfl

theorem conicAffineUnstraighten_straighten (b : Bool) (w : V 2) :
    conicAffineUnstraighten b (conicAffineStraighten b w) = w := by
  have h₁ :
      conicAffineUnstraighten b (conicAffineStraighten b w) (veroneseLinearIndex b) =
        w (veroneseLinearIndex b) := by
    rw [conicAffineUnstraighten_linear,conicAffineStraighten_first,mul_div_cancel₀ _
      veroneseWeight_ne_zero]
  have h₂ :
      conicAffineUnstraighten b (conicAffineStraighten b w) (veroneseSquareIndex b) =
        w (veroneseSquareIndex b) := by
    rw [conicAffineUnstraighten_square,conicAffineStraighten_second,conicAffineStraighten_first,
      sub_add_cancel]
  funext k
  cases b <;> fin_cases k <;> assumption

theorem conicAffineStraighten_unstraighten (b : Bool) (w : V 2) :
    conicAffineStraighten b (conicAffineUnstraighten b w) = w := by
  have h₁ : conicAffineUnstraighten b w (veroneseLinearIndex b) / veroneseWeight = w 0 := by
    rw [conicAffineUnstraighten_linear,mul_comm,mul_div_cancel_right₀ _ veroneseWeight_ne_zero]
  funext k
  fin_cases k
  · exact h₁
  · change conicAffineStraighten b (conicAffineUnstraighten b w) 1 = w 1
    rw [conicAffineStraighten_second, h₁,conicAffineUnstraighten_square,add_sub_cancel_right]

theorem conicAffineStraighten_analytic (b : Bool) : ContDiff ℂ ω (conicAffineStraighten b) := by
  have hu : ContDiff ℂ ω (fun w : V 2 => w (veroneseLinearIndex b) / veroneseWeight) :=
    ((actualProjectiveComplexCoordinate (veroneseLinearIndex b)).contDiff).div_const _
  have hv : ContDiff ℂ ω (fun w : V 2 => w (veroneseSquareIndex b)) :=
    (actualProjectiveComplexCoordinate (veroneseSquareIndex b)).contDiff
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact hu
  · exact hv.sub (hu.pow 2)

theorem conicAffineUnstraighten_analytic (b : Bool) : ContDiff ℂ ω (conicAffineUnstraighten b) := by
  have hu : ContDiff ℂ ω (fun w : V 2 => w 0) := (actualProjectiveComplexCoordinate (0 : Fin 2)).contDiff
  have hv : ContDiff ℂ ω (fun w : V 2 => w 1) := (actualProjectiveComplexCoordinate (1 : Fin 2)).contDiff
  have h₁ : ContDiff ℂ ω (fun w : V 2 => veroneseWeight * w 0) := contDiff_const.mul hu
  have h₂ : ContDiff ℂ ω (fun w : V 2 => w 1+(w 0)^2) := hv.add (hu.pow 2)
  apply contDiff_pi.mpr
  intro k
  cases b <;> fin_cases k
  · exact h₁
  · exact h₂
  · exact h₂
  · exact h₁

def conicAffineStraightenHomeomorph (b : Bool) : V 2 ≃ₜ V 2 where
  toFun := conicAffineStraighten b
  invFun := conicAffineUnstraighten b
  left_inv := conicAffineUnstraighten_straighten b
  right_inv := conicAffineStraighten_unstraighten b
  continuous_toFun := (conicAffineStraighten_analytic b).continuous
  continuous_invFun := (conicAffineUnstraighten_analytic b).continuous

theorem conicAffineStraighten_veronese (b : Bool) (z : V 1) :
    conicAffineStraighten b (veroneseAffine b z) = ![z 0,0] := by
  have H : veroneseAffine b z (veroneseLinearIndex b) / veroneseWeight = z 0 := by
    rw [veroneseAffine_linear,mul_comm,mul_div_cancel_right₀ _ veroneseWeight_ne_zero]
  funext j
  fin_cases j
  · exact H
  · change (conicAffineStraighten b (veroneseAffine b z)) 1 = 0
    rw [conicAffineStraighten_second,H,veroneseAffine_square,sub_self]

def actualProjectiveConicAdaptedChart (b : Bool) : OpenPartialHomeomorph (Q 2) (V 2) :=
  (ordinaryStdChart (veroneseTargetPivot b)).transHomeomorph (conicAffineStraightenHomeomorph b)

@[simp] theorem actualProjectiveConicAdaptedChart_source (b : Bool) :
    (actualProjectiveConicAdaptedChart b).source = (ordinaryStdChart (veroneseTargetPivot b)).source :=
  rfl

@[simp] theorem actualProjectiveConicAdaptedChart_target (b : Bool) :
    (actualProjectiveConicAdaptedChart b).target = univ := by
  change (conicAffineStraightenHomeomorph b).symm ⁻¹' (ordinaryStdChart (veroneseTargetPivot b)).target = univ
  rw [ordinaryStdChart_target,preimage_univ]

theorem actualProjectiveConicAdaptedChart_covers (q : Q 2) (hq : q ∈ actualProjectiveConic) :
    ∃ b : Bool, q ∈ (actualProjectiveConicAdaptedChart b).source := by
  rcases actualProjectiveConic_endpoint_cover q hq with hb | hb
  · exact ⟨false,hb⟩
  · exact ⟨true,hb⟩

theorem actualProjectiveConicAdaptedChart_veronese (b : Bool) (q : Q 1)
    (hq : q ∈ (ordinaryStdChart (veroneseSourcePivot b)).source) :
    actualProjectiveConicAdaptedChart b (actualProjectiveVeronese q) =
      ![ordinaryStdChart (veroneseSourcePivot b) q 0,0] := by
  change conicAffineStraighten b
    (ordinaryStdChart (veroneseTargetPivot b) (actualProjectiveVeronese q)) = _
  rw [actualProjectiveVeronese_chart b q hq,conicAffineStraighten_veronese]

/-- This is the actual analytic graph straightened to the full linear slice. -/
theorem actualProjectiveConicAdaptedChart_linearSlice (b : Bool) :
    actualProjectiveConicAdaptedChart b ''
      (actualProjectiveConic ∩ (actualProjectiveConicAdaptedChart b).source) =
        {w : V 2 | w 1 = 0} := by
  rw [← actualProjectiveVeronese_range]
  ext w
  constructor
  · rintro ⟨_,⟨⟨q,rfl⟩,hq⟩,rfl⟩
    rw [actualProjectiveConicAdaptedChart_source] at hq
    rw [Set.mem_setOf_eq,actualProjectiveConicAdaptedChart_veronese b q
      ((veronese_pivot_source_iff b q).mp hq)]
    rfl
  · intro hw
    let e := ordinaryStdChart (veroneseSourcePivot b)
    let z : V 1 := fun _ => w 0
    have hz : z ∈ e.target := by
      change z ∈ (ordinaryStdChart (veroneseSourcePivot b)).target
      rw [ordinaryStdChart_target]
      exact mem_univ _
    let q := e.symm z
    have hq : q ∈ e.source := e.map_target hz
    refine ⟨actualProjectiveVeronese q,⟨⟨q,rfl⟩,(veronese_pivot_source_iff b q).mpr hq⟩,?_⟩
    rw [actualProjectiveConicAdaptedChart_veronese b q hq,e.right_inv hz]
    funext j
    fin_cases j
    · rfl
    · exact hw.symm

@[reducible] local instance instConicVeroneseProjectiveAtlas (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n
local notation "IC" => 𝓘(ℂ,V 2)
local instance : IsManifold IC ω (Q 2) := actualOrdinaryProjective_isManifold 2

theorem actualProjectiveConicAdaptedChart_analytic (b : Bool) :
    ContMDiffOn IC IC ω (actualProjectiveConicAdaptedChart b)
      (actualProjectiveConicAdaptedChart b).source := by
  have h : ordinaryStdChart (veroneseTargetPivot b) ∈ maximalAtlas IC ω (Q 2) :=
    subset_maximalAtlas (mem_range_self _)
  exact (conicAffineStraighten_analytic b).contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas h)

theorem actualProjectiveConicAdaptedChart_inverse_analytic (b : Bool) :
    ContMDiff IC IC ω ((actualProjectiveConicAdaptedChart b).symm : V 2 → Q 2) := by
  have h : ordinaryStdChart (veroneseTargetPivot b) ∈ maximalAtlas IC ω (Q 2) :=
    subset_maximalAtlas (mem_range_self _)
  have H := contMDiffOn_symm_of_mem_maximalAtlas h
  rw [ordinaryStdChart_target] at H
  exact (contMDiffOn_univ.mp H).comp (conicAffineUnstraighten_analytic b).contMDiff

#print axioms conicAffineUnstraighten_straighten
#print axioms conicAffineStraighten_unstraighten
#print axioms conicAffineStraighten_veronese
#print axioms actualProjectiveConicAdaptedChart_covers
#print axioms actualProjectiveConicAdaptedChart_linearSlice
#print axioms actualProjectiveConicAdaptedChart_analytic
#print axioms actualProjectiveConicAdaptedChart_inverse_analytic
end CannasHarness.Ch16ProjectiveVeronese
