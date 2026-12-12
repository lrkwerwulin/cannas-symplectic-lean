import CannasHarness.Chapter30ActualVectorGlobalSpacetimeMoser
import CannasHarness.Chapter30ActualVectorMoserNarrowDiffeomorph

/-! The literal time-one pullback of the model is the original
two-form on the entire actual narrowed native vector band. Free
actions and smooth reduced quotients are not assumed or used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativeCompactFlow

variable {I F Z D G : Type*} [Fintype I] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {r δ c : ℝ}
local notation "Y" => I→ℝ
local notation "VB" => actualNativeVectorDomainBall Y
local notation "N" => Z×VB r
local notation "S" => Z×VB c
local notation "L" => N×ℝ
local notation "V" => (F×Y)×ℝ
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,V)
local notation "IQ" => ModelWithCorners.prod IP IR

local instance actualVectorEndpointBase (d : ℝ) : IsManifold IH ∞ (Z×VB d) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,F)) (I':=𝓘(ℝ,Y)) Z (VB d)

variable {φ : SmoothAction D G F Z}
  {σ Ω : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 2}
  {P : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 1}
  {t₀ : actualNativeVectorDomainBall (I→ℝ) r} {X : I→D}

/-- Pullback sign is actual, not an endpoint inversion convention:
the native time-one map pulls model Omega back to original sigma. -/
theorem actual_native_vector_moser_narrow_endpoint_pullback
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (hΦ : ContMDiff IQ IP ∞ Φ.eval) (hc : c≤r) (hcδ : c≤δ/4) :
    let j : S→N := actualNativeVectorMoserNarrowIncl hc
    let e := actualNativeVectorMoserNarrowDiffeomorph h Φ hΦ hc hcδ
    (Form.pullback e (Form.pullback j Ω : Form (F×Y) S 2) : Form (F×Y) S 2)=Form.pullback j σ := by
  let j : S→N := actualNativeVectorMoserNarrowIncl hc
  let k := actualNativeVectorMoserNarrowDiffeomorph h Φ hΦ hc hcδ
  let a (t : ℝ) (p : N) : L := (p,t)
  let f : L→L := fun p => Φ.eval (p,1)
  let U : Form V L 2 := actualNativeMoserSpacetimeForm σ P
  have hj : ContMDiff IH IH ∞ j := actual_native_vector_moser_narrow_incl_smooth hc
  have ha (t : ℝ) : ContMDiff IH IP ∞ (a t) := by
    have he : IP=(ModelWithCorners.prod IH IR) := modelWithCornersSelf_prod
    rw [he]
    exact contMDiff_id.prodMk contMDiff_const
  have hf : ContMDiff IP IP ∞ f := hΦ.comp (contMDiff_id.prodMk contMDiff_const)
  have he : f ∘ (a 0 ∘ j) = (a 1 ∘ j) ∘ k := by
    funext p
    change Φ.eval ((actualNativeVectorMoserNarrowIncl hc p,0),1)=
      (actualNativeVectorMoserNarrowIncl hc (actualNativeVectorMoserNarrowEval h Φ hc 0 1 p),1)
    simpa only [zero_add] using actual_native_vector_moser_narrow_eval_full_clock h Φ hc hcδ 0 1
      (by norm_num) (by norm_num) p
  have hU : (Form.pullback f U : Form V L 2)=U :=
    actual_native_vector_suspension_global_time_one_preserves h Φ hΦ
  have hSlice (t : ℝ) : (Form.pullback (a t ∘ j) U : Form (F×Y) S 2)=
      Form.pullback j (actualNativeCouplingAffine σ Ω t) := by
    rw [actual_native_form_pullback_comp j (a t) hj (ha t),show
      (Form.pullback (a t) U : Form (F×Y) N 2)=actualNativeCouplingAffine Ω σ (1-t) from
        actual_native_moser_spacetime_slice Ω σ P h.primitive_smooth h.primitive_exact t,
      actual_native_vector_moser_affine_flip]
  have h0 := (hSlice 0).trans (congrArg (fun A : Form (F×Y) N 2 =>
    (Form.pullback j A : Form (F×Y) S 2)) (actual_native_vector_moser_affine_zero_one σ Ω).1)
  have h1 := (hSlice 1).trans (congrArg (fun A : Form (F×Y) N 2 =>
    (Form.pullback j A : Form (F×Y) S 2)) (actual_native_vector_moser_affine_zero_one σ Ω).2)
  change (Form.pullback k (Form.pullback j Ω : Form (F×Y) S 2) : Form (F×Y) S 2)=Form.pullback j σ
  rw [←h1,←actual_native_form_pullback_comp k (a 1 ∘ j) k.contMDiff ((ha 1).comp hj) U,
    ←he,actual_native_form_pullback_comp (a 0 ∘ j) f ((ha 0).comp hj) hf U,hU,h0]

/-- Actual endpoint preserves all original moment coordinates,
intertwines the full original action and fixes the original zero
slice pointwise. -/
theorem actual_native_vector_moser_narrow_endpoint_geometric
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (hΦ : ContMDiff IQ IP ∞ Φ.eval) (hc : c≤r) (hcδ : c≤δ/4)
    (tc : VB c) (htc : (tc:Y)=0) (ht₀ : (t₀:Y)=0) :
    let k := actualNativeVectorMoserNarrowDiffeomorph h Φ hΦ hc hcδ
    (∀ q : S, ((k q).2:Y)=(q.2:Y)) ∧
    (∀ (g : G) (q : S), k (φ.action g q.1,q.2)=(φ.action g (k q).1,(k q).2)) ∧
    ∀ z : Z,k (z,tc)=(z,tc) := by
  let j : S→N := actualNativeVectorMoserNarrowIncl hc
  let k := actualNativeVectorMoserNarrowDiffeomorph h Φ hΦ hc hcδ
  let ψ := actualNativeVectorMoserSuspendedAction (I:=I) (r:=r) φ
  let U := actualNativeVectorMoserSuspension h
  have hj (p : S) : j (k p)=(Φ.eval ((j p,0),1)).1 :=
    actual_native_vector_moser_narrow_eval_incl h Φ hc 0 1 p
  refine ⟨?_,?_,?_⟩
  · intro p
    have he := congrArg (fun q : N => (q.2:Y)) (hj p)
    exact he.trans (actual_native_vector_moser_complete_flow_preserves_moment h Φ (j p,0) 1)
  · intro g p
    let a : S→S := fun p => (φ.action g p.1,p.2)
    let b : N→N := fun p => (φ.action g p.1,p.2)
    have hb (p : S) : j (a p)=b (j p) := rfl
    have hQ (p : S) : ψ.action g (j p,0)=(b (j p),0) := rfl
    have hE (p : L) : (ψ.action g p).1=b p.1 := rfl
    apply actual_native_vector_moser_narrow_incl_injective hc
    change j (k (a p)) = j (a (k p))
    rw [hj (a p),hb p,hb (k p),hj p,←hQ p]
    exact (congrArg Prod.fst (actual_native_complete_flow_equivariant ψ U Φ
      (actual_native_vector_moser_suspension_equivariant h) g (j p,0) 1)).trans (hE _)
  · intro z
    have hz : j (z,tc)=(z,t₀) := Prod.ext rfl (Subtype.ext (htc.trans ht₀.symm))
    apply actual_native_vector_moser_narrow_incl_injective hc
    change j (k (z,tc))=j (z,tc)
    rw [hj,hz]
    have hF := actual_native_vector_moser_complete_flow_fixes_original_zero ht₀ h Φ z 0
      (by norm_num) 1 (by norm_num)
    exact congrArg Prod.fst hF

#print axioms actual_native_vector_moser_narrow_endpoint_pullback
#print axioms actual_native_vector_moser_narrow_endpoint_geometric
end CannasHarness.Smooth.Ch30BookCircle
