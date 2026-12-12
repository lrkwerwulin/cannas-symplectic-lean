import CannasHarness.Chapter30ActualCircleMoserEndpointPullback
import CannasHarness.Chapter30ActualCircleMoserCompleteFixedZero

/-! Cannas Lemma 30.6, printed p.193 (physical 201), literal
original circle, proper scalar moment, free zero level and the
chosen smooth invariant normalized connection. Construct a native
equivariant symplectomorphism of actual open neighborhoods
intertwining the same original moments and fixing the embedded
zero slice pointwise. No flow, primitive or tube is a hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow Ch27NativePullback

section Pullback
variable {F E S M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ,F) ∞ S]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- A true native diffeomorphism onto an actual open subset pulls
the original ambient symplectic form back to a native symplectic
form. Both differential inverses are proved from the actual maps. -/
theorem actual_native_open_diffeomorphism_pullback_symplectic
    (w : SymplecticForm E M) (U : Opens M) (e : Diffeomorph IF IE S U ∞) :
    (Form.pullback (fun q : S => (e q:M)) w.form : Form F S 2).IsSymplectic := by
  let f : S→M := fun q => (e q:M)
  have hf : ContMDiff IF IE ∞ f := contMDiff_subtype_val.comp e.contMDiff
  refine ⟨native_pullback_smooth f hf w.form w.isSymplectic.1,
    native_pullback_closed f hf w.form w.isSymplectic.1 w.isSymplectic.2.1,?_⟩
  intro p u hu
  let A : F→L[ℝ] E := mfderiv IF IE e p
  let B : E→L[ℝ] F := mfderiv IE IF e.symm (e p)
  have hBA : B.comp A=ContinuousLinearMap.id ℝ F := by
    have he : e.symm ∘ e=(id : S→S) := funext e.symm_apply_apply
    have hC : (show F→L[ℝ] F from mfderiv IF IF (e.symm ∘ e) p)=B.comp A :=
      mfderiv_comp p (e.symm.contMDiff.mdifferentiableAt (by simp))
        (e.contMDiff.mdifferentiableAt (by simp))
    rw [he,mfderiv_id] at hC
    exact hC.symm
  have hAB : A.comp B=ContinuousLinearMap.id ℝ E := by
    have he : e ∘ e.symm=(id : U→U) := funext e.apply_symm_apply
    have hC : (show E→L[ℝ] E from mfderiv IE IE (e ∘ e.symm) (e p))=
        (show F→L[ℝ] E from mfderiv IF IE e (e.symm (e p))).comp B :=
      mfderiv_comp (e p) (e.contMDiff.mdifferentiableAt (by simp))
        (e.symm.contMDiff.mdifferentiableAt (by simp))
    rw [he,mfderiv_id,e.symm_apply_apply] at hC
    exact hC.symm
  have hA : (show F→L[ℝ] E from mfderiv IF IE f p)=A := by
    have hv : MDifferentiableAt IE IE (Subtype.val : U→M) (e p) :=
      (contMDiff_subtype_val (I:=IE) (U:=U) (n:=∞)).mdifferentiableAt (by simp)
    have hC : (show F→L[ℝ] E from mfderiv IF IE f p)=
        (show E→L[ℝ] E from mfderiv IE IE (Subtype.val : U→M) (e p)).comp A :=
      mfderiv_comp p hv (e.contMDiff.mdifferentiableAt (by simp))
    rw [actual_moment_open_subtype_val_mfderiv,ContinuousLinearMap.id_comp] at hC
    exact hC
  have hW : A u=0 := by
    apply w.isSymplectic.2.2 (f p) (A u)
    intro v
    have hv : A (B v)=v := congrArg (fun L : E→L[ℝ] E => L v) hAB
    have hU := hu (B v)
    rw [actual_native_form_eval₂_pullback,hA,hv] at hU
    exact hU
  have hU : B (A u)=u := congrArg (fun L : F→L[ℝ] F => L u) hBA
  rw [hW,map_zero] at hU
  exact hU.symm
end Pullback

variable {G E : Type} {M F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "IK" => ModelWithCorners.prod IH IR
local notation "IP" => 𝓘(ℝ,(F×ℝ)×ℝ)

local instance (priority := 10) actualFinalCircleChart (d : ℝ) :
    ChartedSpace (F×ℝ) (Z×nativeMomentInterval d) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval d)
local instance (priority := 10) actualFinalCircleSpacetimeChart (d : ℝ) :
    ChartedSpace ((F×ℝ)×ℝ) ((Z×nativeMomentInterval d)×ℝ) :=
  prodChartedSpace (F×ℝ) (Z×nativeMomentInterval d) ℝ ℝ
local instance actualFinalCircleMani (d : ℝ) : IsManifold IH ∞ (Z×nativeMomentInterval d) := by
  have h : IsManifold IZ ∞ (Z×nativeMomentInterval d) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
local instance actualFinalCircleSpacetimeMani (d : ℝ) :
    IsManifold IP ∞ ((Z×nativeMomentInterval d)×ℝ) := by
  have h : IsManifold IK ∞ ((Z×nativeMomentInterval d)×ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- Cannas Lemma 30.6. Use the actual fixed connection of §30.2
and the literal moment on both whole smaller open products.
The model is written with i*ω, identically π*ω_red by the
native defining reduction identity. -/
theorem actual_cannas_lemma_30_6
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    ∃ (c : ℝ) (hc : 0<c)
      (d : Diffeomorph IH IE (Z×nativeMomentInterval c) (nativeMomentBand μ hμ.continuous c) ∞),
      let β : Form F Z 2 := Form.pullback i.inclusion w.form
      let σ := actualNativeCouplingForm (δ:=c) β α
      σ.IsSymplectic ∧
      (Form.pullback (fun p => (d p:M)) w.form : Form (F×ℝ) (Z×nativeMomentInterval c) 2)=σ ∧
      (∀ (p : Z×nativeMomentInterval c), μ (d p:M)=(p.2:ℝ)) ∧
      (∀ (g : G) (z : Z) (t : nativeMomentInterval c),
        (d (φ.action g z,t):M)=ψ.action g (d (z,t):M)) ∧
      ∀ z : Z, (d (z,⟨0,show (0:ℝ)∈Ioo (-c) c from ⟨by linarith,hc⟩⟩):M)=i.inclusion z := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  letI : T2Space Z := T2Space.of_injective_continuous i.closedEmbedding.2.1
    i.closedEmbedding.1.1.continuous
  letI : CompactSpace Z := ⟨by
    have hk : IsCompact (i.inclusion ⁻¹' (μ ⁻¹' {0})) :=
      i.closedEmbedding.2.2 _ (hProper.isCompact_preimage isCompact_singleton)
    rw [←hLevel,preimage_range] at hk
    exact hk⟩
  obtain ⟨δ,hδ,e,hMoment₀,hZero,hEq⟩ :=
    actual_original_free_circle_moment_smooth_tube ψ φ w μ hμ hProper hμInv i hLevel hI hFree hHam
  let N := Z×nativeMomentInterval δ
  let t₀ : nativeMomentInterval δ := ⟨0,show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩⟩
  let f : N→M := fun p => (e p:M)
  have hf : ContMDiff IZ IE ∞ f := contMDiff_subtype_val.comp e.contMDiff
  have hMoment (p : N) : μ (e p:M)=(p.2:ℝ) := hMoment₀ p.1 p.2
  obtain ⟨ε,h⟩ := actual_original_circle_moser_pencil_data ψ φ w hψ μ hμ i hLevel hI hFree hHam
    f hf hEq hMoment₀ t₀ rfl hZero α hα hNorm hαInv
  let β : Form F Z 2 := Form.pullback i.inclusion w.form
  let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
  let σ := actualNativeCouplingForm (δ:=δ) β α
  let P := actualNativeFlatCircleRelativePrimitive (Γ-σ)
  obtain ⟨Φ,hΦ⟩ := exists_actual_circle_moser_suspension_complete_flow φ Γ σ P t₀ h
  let c := ε/4
  have hc : 0<c := by dsimp [c]; linarith [h.radius_pos]
  have hcδ : c≤δ := by dsimp [c]; linarith [h.radius_pos,h.radius_lt]
  let S := Z×nativeMomentInterval c
  let U := nativeMomentBand μ hμ.continuous c
  let j : S→N := actualNativeCircleMomentProductIncl hcδ
  obtain ⟨e₀,he₀⟩ := actual_native_circle_moment_tube_restrict μ hμ hcδ e hMoment
  let eT : Diffeomorph IH IE S U ∞ :=
    ⟨e₀.toEquiv,(by rw [modelWithCornersSelf_prod]; exact e₀.contMDiff),
      (by rw [modelWithCornersSelf_prod]; exact e₀.symm.contMDiff)⟩
  let k := actualNativeCircleMoserEndpointDiffeomorph φ Γ σ P t₀ h Φ hcδ (le_refl c) hΦ
  let d := k.trans eT
  let w₀ := actualNativeCouplingForm (δ:=c) β α
  let fT : S→M := fun p => (eT p:M)
  have hT : ContMDiff IH IE ∞ fT := contMDiff_subtype_val.comp eT.contMDiff
  have hE (p : S) : fT p=f (j p) := he₀ p
  have hj : ContMDiff IH IH ∞ j := actual_native_circle_moment_product_incl_smooth hcδ
  have hf' : ContMDiff IH IE ∞ f := by rw [modelWithCornersSelf_prod]; exact hf
  have hPJ : (Form.pullback j Γ : Form (F×ℝ) S 2)=Form.pullback fT w.form := by
    rw [show Γ=(Form.pullback f w.form : Form (F×ℝ) N 2) from rfl,
      ← actual_native_form_pullback_comp j f hj hf' w.form]
    exact congrArg (fun a : S→M => (Form.pullback a w.form : Form (F×ℝ) S 2)) (funext hE).symm
  have hPull : (Form.pullback (fun p => (d p:M)) w.form : Form (F×ℝ) S 2)=w₀ := by
    change Form.pullback (fT ∘ k) w.form=w₀
    rw [actual_native_form_pullback_comp k fT k.contMDiff hT w.form,←hPJ,
      actual_circle_moser_endpoint_pullback_comparison φ Γ σ P t₀ h Φ hcδ (le_refl c) hΦ,
      actual_native_circle_coupling_restrict hcδ β α hα]
  have h_k := actual_native_circle_moser_endpoint_moment_equivariant φ Γ σ P t₀ h Φ hcδ (le_refl c) hΦ
  refine ⟨c,hc,d,?_,hPull,?_,?_,?_⟩
  · change w₀.IsSymplectic
    rw [←hPull]
    exact actual_native_open_diffeomorphism_pullback_symplectic w U d
  · intro p
    change μ (fT (k p))=(p.2:ℝ)
    rw [hE]
    exact (hMoment (j (k p))).trans (h_k.1 p)
  · intro g z t
    change fT (k (φ.action g z,t))=ψ.action g (fT (k (z,t)))
    rw [hE,hE,h_k.2 g (z,t)]
    exact hEq g (k (z,t)).1 (j (k (z,t))).2
  · intro z
    let p : S := (z,⟨0,show (0:ℝ)∈Ioo (-c) c from ⟨by linarith,hc⟩⟩)
    let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hcδ
    have hp : j p=(z,t₀) := Prod.ext rfl (Subtype.ext rfl)
    have hp₀ : J (p,(0:ℝ))=((z,t₀),0) := Prod.ext hp rfl
    have hp₁ : J (p,(1:ℝ))=((z,t₀),1) := Prod.ext hp rfl
    let Q := actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hcδ
    have hJ₀ : J (Q ((p,0),1))=Φ.eval (J (p,0),1) :=
      actual_native_circle_moser_narrow_eval_incl φ Γ σ P t₀ h Φ hcδ ((p,0),1)
    have hJ : J (Q ((p,0),1))=J (p,1) := by
      rw [hJ₀,hp₀,hp₁]
      simpa using actual_native_circle_moser_complete_flow_fixes_original_zero φ Γ σ P t₀ rfl h Φ
        z 0 (by norm_num) 1 (by norm_num)
    have hkp : k p=p := congrArg Prod.fst (actual_native_circle_moser_narrow_space_incl_injective hcδ hJ)
    change fT (k p)=i.inclusion z
    rw [hkp,hE,hp]
    exact hZero z

#print axioms actual_native_open_diffeomorphism_pullback_symplectic
#print axioms actual_cannas_lemma_30_6
end CannasHarness.Smooth.Ch30ActualCircleCoupling
