import CannasHarness.Chapter30ActualNativeNullCompleteFlowTransport
import CannasHarness.Chapter30ActualNativeClosedSpacetimeForm
import CannasHarness.Chapter30ActualVectorMoserCompleteClock

/-! The exact native vector-moment cutoff suspension is globally
null for the actual closed Moser spacetime form. This applies even
on the edge of support or outside the nondegenerate pencil buffer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativeCompactFlow

section Affine
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

theorem actual_native_vector_moser_affine_flip
    (A B : Form E M 2) (s : ℝ) :
    actualNativeCouplingAffine B A (1-s)=actualNativeCouplingAffine A B s := by
  unfold actualNativeCouplingAffine
  rw [show 1-(1-s)=s by ring,add_comm]

theorem actual_native_vector_moser_affine_zero_one (A B : Form E M 2) :
    actualNativeCouplingAffine A B 0=A ∧ actualNativeCouplingAffine A B 1=B := by
  simp [actualNativeCouplingAffine]
end Affine

variable {I F Z D G : Type*} [Fintype I] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {r δ : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "L" => N×ℝ
local notation "E" => ((F×Y)×ℝ)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,E)
local notation "IQ" => ModelWithCorners.prod IP IR

local instance actualVectorClosedSpacetimeBase : IsManifold IH ∞ N := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,F)) (I':=𝓘(ℝ,Y)) Z VA

local instance actualVectorClosedSpacetimeNative : IsManifold IP ∞ L := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IH) (I':=IR) N ℝ

variable {φ : SmoothAction D G F Z}
  {σ Ω : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 2}
  {P : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 1}
  {t₀ : actualNativeVectorDomainBall (I→ℝ) r} {X : I→D}

theorem actual_native_vector_suspension_globally_null
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) (q : L) (v : E) :
    Form.eval₂ (actualNativeMoserSpacetimeForm σ P) q
      (show E from (actualNativeVectorMoserSuspension h).atPoint q) v=0 := by
  let C : E [⋀^Fin 2]→L[ℝ]ℝ := (actualNativeMoserSpacetimeForm σ P) q
  let U : F×Y := actualNativeSignedPencilField σ Ω P q.2 q.1
  let b := actualNativeVectorMoserWeight h.radius_pos q
  change C ![b • ((U,1):E),v]=0
  rw [← nativePairContraction_eval,map_smul,smul_apply,nativePairContraction_eval]
  by_cases hb : b=0
  · rw [hb,zero_smul]
  · have hq := actual_native_vector_moser_compact_region_inside h.radius_pos
        (actual_native_vector_moser_weight_tsupport h.radius_pos (subset_closure hb))
    have hs : q.2∈Icc (-1:ℝ) 2 := Ioo_subset_Icc_self hq.1
    have hp : ‖(q.1.2:Y)‖<δ := hq.2
    have hEq (u : F×Y) : Form.eval₂ (actualNativeCouplingAffine Ω σ (1-q.2)) q.1 U u=
        -Form.eval₁ P q.1 u := by
      rw [actual_native_vector_moser_affine_flip]
      exact actual_native_signed_pencil_contraction σ Ω P q.2 q.1 (h.nd q.2 hs q.1 hp) u
    have hK : C ![((U,1):E),v]=0 :=
      actual_native_moser_spacetime_null_of_signed_equation Ω σ P h.primitive_smooth
        h.primitive_exact q.1 q.2 U hEq (h.field_horizontal q.2 hs q.1 hp).2 v
    rw [hK,smul_zero]

/-- Global equality of actual ambient pullbacks. No restriction
or integrability of a time-local artificial field is assumed. -/
theorem actual_native_vector_suspension_global_time_one_preserves
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (hΦ : ContMDiff IQ IP ∞ Φ.eval) :
    let W := actualNativeMoserSpacetimeForm σ P
    (Form.pullback (fun q : L => Φ.eval (q,1)) W : Form E L 2)=W := by
  let W := actualNativeMoserSpacetimeForm σ P
  have hW := actual_native_moser_spacetime_smooth_closed σ h.σ_smooth h.σ_closed P h.primitive_smooth
  exact actual_native_complete_null_flow_time_one_preserves Φ hΦ W hW.1 hW.2
    (actual_native_vector_suspension_globally_null h)

#print axioms actual_native_vector_moser_affine_flip
#print axioms actual_native_vector_suspension_globally_null
#print axioms actual_native_vector_suspension_global_time_one_preserves
end CannasHarness.Smooth.Ch30BookCircle
