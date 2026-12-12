import CannasHarness.Chapter28ActualMaskedNativeFlowTrace
import CannasHarness.Chapter28ActualNativeLocalFormTransport
import CannasHarness.Chapter30ActualNativeClosedSpacetimeForm
import CannasHarness.Chapter30ActualNativeInversePencil
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMaskedSignedMoserPullback
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualMaskedNativeFlowTrace

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ((IE).prod (IR))
local notation "IT" => 𝓘(ℝ,E×ℝ)
local notation "Alt" => (E[⋀^Fin 2]→L[ℝ]ℝ)
local notation "N" => (M×ℝ)
local instance nativeSlateChart : ChartedSpace (E×ℝ) N := prodChartedSpace E M ℝ ℝ
local instance nativeSlateSmooth : IsManifold IT ∞ N := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IE) (I':=IR) (n:=∞) M ℝ

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actual_native_affine_reverse (ω₀ ω₁ : Form E M 2) (s : ℝ) :
    actualNativeCouplingAffine ω₁ ω₀ (1-s)=actualNativeCouplingAffine ω₀ ω₁ s := by
  simp only [actualNativeCouplingAffine,sub_sub_cancel,add_comm]

/-- The computed true signed field lies in the kernel of the exact
closed spacetime form; self-pairing is derived by alternation, not
given as a separate horizontal or vanishing assumption. -/
theorem actualNativeSignedMoserField_spacetime_null
    (ω₀ ω₁ : SymplecticForm E M) (α : Form E M 1) (hα : α.IsSmooth)
    (hd : Form.exteriorDerivative α=ω₁.form-ω₀.form)
    (p : M) (t : ℝ) (hND : actualNativeLeftNondegenerate
      (show Alt from actualNativeCouplingAffine ω₀.form ω₁.form t p)) (w : E×ℝ) :
    Form.eval₂ (actualNativeMoserSpacetimeForm ω₀.form α) (p,t)
      (actualNativeSignedPencilField ω₀.form ω₁.form α t p,(1:ℝ)) w=0 := by
  let X : E := actualNativeSignedPencilField ω₀.form ω₁.form α t p
  let Q : Alt := actualNativeCouplingAffine ω₀.form ω₁.form t p
  have hX := actual_native_signed_pencil_contraction ω₀.form ω₁.form α t p hND
  have hAlt : Q ![X,X]=0 :=
    Q.map_eq_zero_of_eq _ (show (![X,X] : Fin 2→E) 0=![X,X] 1 from rfl) (by decide)
  have hSelf : Form.eval₁ α p X=0 := by
    have he : -Form.eval₁ α p X=0 := (hX X).symm.trans hAlt
    exact neg_eq_zero.mp he
  apply actual_native_moser_spacetime_null_of_signed_equation ω₁.form ω₀.form α hα hd p t X _ hSelf w
  rw [actual_native_affine_reverse]
  exact hX

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem maskedTrace_pullback_eventuallyAt
    (f g : M→N) (A : Form (E×ℝ) N 2) (p : M) (h : f=ᶠ[𝓝 p]g) :
    Form.pullback (E:=E) (F:=E×ℝ) f A p=Form.pullback (E:=E) (F:=E×ℝ) g A p := by
  have hf : f p=g p := h.eq_of_nhds
  let df : E→L[ℝ](E×ℝ) := mfderiv IE IT f p
  let dg : E→L[ℝ](E×ℝ) := mfderiv IE IT g p
  have hd : df=dg := h.mfderiv_eq
  change (A (f p)).compContinuousLinearMap df=(A (g p)).compContinuousLinearMap dg
  rw [hf,hd]

/-- Pullback at literal time one of a true signed flow, with the
correct direction omega_1 ↦ omega_0. This is exact on the actual
open one-region, not just at the marked zero orbit or modulo jets. -/
theorem actualNativeMaskedSignedMoser_time_one_pullback
    (ω₀ ω₁ : SymplecticForm E M) (α : Form E M 1) (hα : α.IsSmooth)
    (hd : Form.exteriorDerivative α=ω₁.form-ω₀.form)
    (Φ : M×ℝ→M) (hΦ : ContMDiff IP IE ∞ Φ) (hΦ0 : ∀ p : M,Φ (p,0)=p)
    (V : Set M)
    (hFlow : ∀ p∈V,∀ t∈Icc (0:ℝ) 1,
      actualNativeLeftNondegenerate (show Alt from actualNativeCouplingAffine ω₀.form ω₁.form t (Φ (p,t))) ∧
      HasMFDerivAt IR IE (fun s : ℝ↦Φ (p,s)) t
        ((1:ℝ→L[ℝ]ℝ).smulRight (actualNativeSignedPencilField ω₀.form ω₁.form α t (Φ (p,t)))))
    (χ : M→ℝ) (hχ : ContMDiff IE IR ∞ χ)
    (hχ0 : ∀ p∉V,χ p=0) (hχI : ∀ p,χ p∈Icc (0:ℝ) 1)
    (B : Set M) (hB : IsOpen B) (hB1 : ∀ p∈B,χ p=1) :
    ∀ p∈B,Form.pullback (E:=E) (F:=E) (fun q : M↦Φ (q,1)) ω₁.form p=ω₀.form p := by
  let Γ := actualNativeMoserSpacetimeForm ω₀.form α
  have hΓ := actual_native_moser_spacetime_smooth_closed ω₀.form ω₀.isSymplectic.1
    ω₀.isSymplectic.2.1 α hα
  have hVert (p : M) (hp : p∈V) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (w : E×ℝ) :
      let J : ℝ→L[ℝ]E := mfderiv IR IE (fun t : ℝ↦Φ (p,t)) s
      Form.eval₂ Γ (Φ (p,s),s) (J 1,(1:ℝ)) w=0 := by
    let J : ℝ→L[ℝ]E := mfderiv IR IE (fun t : ℝ↦Φ (p,t)) s
    let X : E := actualNativeSignedPencilField ω₀.form ω₁.form α s (Φ (p,s))
    have hD₁ : J 1=(1:ℝ→L[ℝ]ℝ).smulRight X 1 :=
      congrArg (fun Z : ℝ→L[ℝ]E↦Z 1) (hFlow p hp s hs).2.mfderiv
    have hD : J 1=X := hD₁.trans (by change (1:ℝ) • X=X; rw [one_smul])
    change Form.eval₂ Γ (Φ (p,s),s) (J 1,(1:ℝ)) w=0
    rw [hD]
    exact actualNativeSignedMoserField_spacetime_null ω₀ ω₁ α hα hd (Φ (p,s)) s (hFlow p hp s hs).1 w
  let F := actualNativeMaskedFlowTrace Φ χ
  let H (s : ℝ) : N→N := fun q↦F (q,s)
  let i (s : ℝ) : M→N := fun p↦(p,s)
  let f : M→M := fun p↦Φ (p,1)
  have hH (s : ℝ) : ContMDiff IT IT ∞ (H s) :=
    (actualNativeMaskedFlowTrace_smooth Φ hΦ χ hχ).comp (contMDiff_id.prodMk contMDiff_const)
  have hi (s : ℝ) : ContMDiff IE IT ∞ (i s) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hf : ContMDiff IE IE ∞ f := hΦ.comp (contMDiff_id.prodMk contMDiff_const)
  have hEq : (Form.pullback (E:=E×ℝ) (F:=E×ℝ) (H 1) Γ)=
      (Form.pullback (E:=E×ℝ) (F:=E×ℝ) (H 0) Γ) :=
    actualNativeMaskedFlowTrace_preserves_endpoints Φ hΦ χ hχ V hχ0 hχI Γ hΓ.1 hΓ.2 hVert
  have hs0 : Form.pullback (E:=E) (F:=E×ℝ) (i 0) Γ=ω₀.form := by
    rw [actual_native_moser_spacetime_slice ω₁.form ω₀.form α hα hd]
    simp [actualNativeCouplingAffine]
  have hs1 : Form.pullback (E:=E) (F:=E×ℝ) (i 1) Γ=ω₁.form := by
    rw [actual_native_moser_spacetime_slice ω₁.form ω₀.form α hα hd]
    simp [actualNativeCouplingAffine]
  have h0 : H 0 ∘ i 0=i 0 := by
    funext p
    change (Φ (p,χ p * Real.smoothTransition 0),χ p * Real.smoothTransition 0)=(p,0)
    rw [Real.smoothTransition.zero,mul_zero,hΦ0]
  intro p hp
  have h1 : H 1 ∘ i 0=ᶠ[𝓝 p] i 1 ∘ f := by
    filter_upwards [hB.mem_nhds hp] with q hq
    change (Φ (q,χ q * Real.smoothTransition 1),χ q * Real.smoothTransition 1)=(Φ (q,1),1)
    rw [hB1 q hq,Real.smoothTransition.one,mul_one]
  have hc1 := actualNativeForm_pullback_comp_at (i 0) (H 1) Γ p
    ((hi 0).mdifferentiableAt (by simp)) ((hH 1).mdifferentiableAt (by simp))
  have hc0 := actualNativeForm_pullback_comp_at (i 0) (H 0) Γ p
    ((hi 0).mdifferentiableAt (by simp)) ((hH 0).mdifferentiableAt (by simp))
  have hcf := actualNativeForm_pullback_comp_at f (i 1) Γ p
    (hf.mdifferentiableAt (by simp)) ((hi 1).mdifferentiableAt (by simp))
  rw [hs1] at hcf
  rw [h0,hs0] at hc0
  exact hcf.symm.trans ((maskedTrace_pullback_eventuallyAt _ _ Γ p h1).symm.trans
    (hc1.trans ((congrArg (fun Ω : Form (E×ℝ) N 2↦
      Form.pullback (E:=E) (F:=E×ℝ) (i 0) Ω p) hEq).trans hc0.symm)))

end CannasHarness.Chapter28ActualMaskedSignedMoserPullback
