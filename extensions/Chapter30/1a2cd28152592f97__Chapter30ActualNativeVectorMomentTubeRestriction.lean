import CannasHarness.Chapter30ActualVectorMoserNarrowDiffeomorph

/-! An original product-tube diffeomorphism with the exact vector
moment identity restricts to an actual smaller original band. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I F Z E M : Type*} [Fintype I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] {r c : ℝ}
local notation "Y" => I→ℝ
local notation "VB" => actualNativeVectorDomainBall Y
local notation "N" => Z×VB r
local notation "S" => Z×VB c
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_vector_original_moment_tube_restrict
    (μ : M→Y) (hμ : Continuous μ) (a : Y) (hc : c≤r)
    (e : Diffeomorph IH IE N (actualNativeVectorMomentBand μ hμ a r) ∞)
    (hM : ∀ p : N, μ (e p:M)=a+(p.2:Y)) :
    ∃ e₀ : Diffeomorph IH IE S (actualNativeVectorMomentBand μ hμ a c) ∞,
      ∀ p : S,(e₀ p:M)=(e (actualNativeVectorMoserNarrowIncl hc p):M) := by
  let U := actualNativeVectorMomentBand μ hμ a r
  let W := actualNativeVectorMomentBand μ hμ a c
  let j : S→N := actualNativeVectorMoserNarrowIncl hc
  have hj : ContMDiff IH IH ∞ j := actual_native_vector_moser_narrow_incl_smooth hc
  let η : W→U := fun p => ⟨p.val, (show dist (μ (p:M)) a<c from p.2).trans_le hc⟩
  have hη : ContMDiff IE IE ∞ η := (ContMDiff.subtypeVal_comp_iff U η).mp contMDiff_subtype_val
  have hfW (p : S) : (e (j p):M)∈W := by
    change dist (μ (e (j p):M)) a<c
    rw [hM,dist_eq_norm,add_sub_cancel_left]
    have hp : dist (p.2:Y) 0<c := p.2.2
    rwa [dist_zero_right] at hp
  let f : S→W := fun p => ⟨e (j p),hfW p⟩
  have hf₀ : ContMDiff IH IE ∞ (fun p : S => (e (j p):M)) :=
    (contMDiff_subtype_val (I:=IE) (U:=U) (n:=∞)).comp (e.contMDiff.comp hj)
  have hf : ContMDiff IH IE ∞ f := (ContMDiff.subtypeVal_comp_iff W f).mp hf₀
  let g₀ : W→N := e.symm ∘ η
  have hg₀ : ContMDiff IE IH ∞ g₀ := e.symm.contMDiff.comp hη
  have hRev (p : W) : ((g₀ p).2:Y)∈VB c := by
    have hQ := hM (g₀ p)
    change μ (e (e.symm (η p)):M)=a+((g₀ p).2:Y) at hQ
    rw [e.apply_symm_apply] at hQ
    have hp : dist (μ (η p:M)) a<c := p.2
    rw [hQ,dist_eq_norm,add_sub_cancel_left] at hp
    change dist ((g₀ p).2:Y) 0<c
    rwa [dist_zero_right]
  let g : W→S := fun p => ((g₀ p).1,⟨(g₀ p).2,hRev p⟩)
  have hx : ContMDiff IH IY ∞ (fun p : N => (p.2:Y)) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_subtype_val.comp contMDiff_snd
  have hgr : ContMDiff IE IY ∞ (fun p : W => (g p).2) :=
    (ContMDiff.subtypeVal_comp_iff (VB c) _).mp (hx.comp hg₀)
  have hz : ContMDiff IH 𝓘(ℝ,F) ∞ (Prod.fst : N→Z) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hg : ContMDiff IE IH ∞ g := by
    rw [modelWithCornersSelf_prod]; exact (hz.comp hg₀).prodMk hgr
  have hJ (p : W) : j (g p)=g₀ p := Prod.ext rfl (Subtype.ext rfl)
  have hfg (p : W) : f (g p)=p := by
    apply Subtype.ext
    change (e (j (g p)):M)=(p:M)
    rw [hJ]
    change (e (e.symm (η p)):M)=(p:M)
    rw [e.apply_symm_apply]
  have hgf (p : S) : g (f p)=p := by
    apply actual_native_vector_moser_narrow_incl_injective hc
    change j (g (f p))=j p
    rw [hJ]
    have hηf : η (f p)=e (j p) := Subtype.ext rfl
    change e.symm (η (f p))=j p
    rw [hηf,e.symm_apply_apply]
  exact ⟨⟨⟨f,g,hgf,hfg⟩,hf,hg⟩,fun _ => rfl⟩

#print axioms actual_native_vector_original_moment_tube_restrict
end CannasHarness.Smooth.Ch30BookCircle
