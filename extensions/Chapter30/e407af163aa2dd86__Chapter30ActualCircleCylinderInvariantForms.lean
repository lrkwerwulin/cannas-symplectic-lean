import CannasHarness.Chapter30ActualNativePullbackAlgebra
import CannasHarness.Chapter30ActualHorizontalCouplingDifference

/-! The actual diagonal circle action on the actual open moment
cylinder preserves the original pulled form and model coupling,
hence the actual smooth closed horizontal difference. Native
naturality is verified, not assumed as an invariant pencil API. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {δ : ℝ} {G E Z M F : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "IA" => ModelWithCorners.prod IR IH
local notation "N" => Z×nativeMomentInterval δ

local instance (priority := 10) invariantCylinderProductChart : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)

/-- Literal product of the actual original action with trivial time
action, in its inherited native open product manifold. -/
def actualNativeCircleCylinderAction (φ : SmoothAction ℝ G F Z) :
    SmoothAction ℝ G (F×ℝ) N where
  action g p := (φ.action g p.1,p.2)
  one p := Prod.ext (φ.one p.1) rfl
  mul g h p := Prod.ext (φ.mul g h p.1) rfl
  smooth := by
    have hZ : ContMDiff IA IF ∞ (fun q : G×N => φ.action q.1 q.2.1) :=
      φ.smooth.comp (contMDiff_fst.prodMk
        (actual_native_cylinder_fst_smooth.comp contMDiff_snd))
    have hT : ContMDiff IH IR ∞ (Prod.snd : N→nativeMomentInterval δ) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    have hP : ContMDiff IA IZ ∞ (fun q : G×N => (φ.action q.1 q.2.1,q.2.2)) :=
      hZ.prodMk (hT.comp contMDiff_snd)
    have hEq : IH=IZ := modelWithCornersSelf_prod
    exact hEq.symm ▸ hP

theorem actual_native_cylinder_action_element_smooth (φ : SmoothAction ℝ G F Z) (g : G) :
    ContMDiff IH IH ∞ ((actualNativeCircleCylinderAction (δ:=δ) φ).action g) :=
  (actualNativeCircleCylinderAction φ).smooth.comp (contMDiff_const.prodMk contMDiff_id)

variable [IsManifold 𝓘(ℝ,F) ∞ Z]
local instance invariantCylinderProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
private theorem actual_native_cylinder_fst_pull_invariant {k : ℕ}
    (φ : SmoothAction ℝ G F Z) (g : G) (A : Form F Z k)
    (hA : Form.pullback (φ.action g) A=A) :
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    let C : Form (F×ℝ) N k := Form.pullback (Prod.fst : N→Z) A
    Form.pullback a C=C := by
  let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
  let r : N→Z := Prod.fst
  have hr : ContMDiff IH IF ∞ r := actual_native_cylinder_fst_smooth
  have ha := actual_native_cylinder_action_element_smooth (δ:=δ) φ g
  have hφ : ContMDiff IF IF ∞ (φ.action g) :=
    φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hF : r ∘ a=φ.action g ∘ r := rfl
  dsimp only
  change Form.pullback a (Form.pullback r A : Form (F×ℝ) N k)=Form.pullback r A
  rw [← actual_native_form_pullback_comp a r ha hr A,hF,
    actual_native_form_pullback_comp r (φ.action g) hr hφ A,hA]

variable [FiniteDimensional ℝ F]

theorem actual_native_coupling_form_invariant_under_cylinder_action
    (φ : SmoothAction ℝ G F Z) (g : G) (β : Form F Z 2)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hβInv : Form.pullback (φ.action g) β=β)
    (hαInv : Form.pullback (φ.action g) α=α) :
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    let σ := actualNativeCouplingForm (δ:=δ) β α
    Form.pullback a σ=σ := by
  let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
  let r : N→Z := Prod.fst
  let B : Form (F×ℝ) N 2 := Form.pullback r β
  let A : Form (F×ℝ) N 1 := Form.pullback r α
  let x : N→ℝ := fun p => p.2
  let W : Form (F×ℝ) N 1 := fun p => x p • A p
  have hAinv : Form.pullback a A=A := actual_native_cylinder_fst_pull_invariant φ g α hαInv
  have hBinv : Form.pullback a B=B := actual_native_cylinder_fst_pull_invariant φ g β hβInv
  have hWinv : Form.pullback a W=W := by
    change Form.pullback a ((fun p : N => x p • A p) : Form (F×ℝ) N 1)=W
    rw [actual_native_form_pullback_time_weight a x A,hAinv]
    rfl
  have hAs : A.IsSmooth := Ch27NativePullback.native_pullback_smooth r actual_native_cylinder_fst_smooth α hα
  have hWs : W.IsSmooth := actual_native_scalar_form_smooth x actual_native_cylinder_time_smooth A hAs
  have hD : (Form.pullback a (Form.exteriorDerivative W) : Form (F×ℝ) N 2)=
      Form.exteriorDerivative W := by
    rw [← actual_native_form_exterior_pullback a
      (actual_native_cylinder_action_element_smooth φ g) W hWs,hWinv]
  change Form.pullback a (B-Form.exteriorDerivative W)=B-Form.exteriorDerivative W
  rw [actual_native_form_pullback_sub,hBinv,hD]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Actual original equivariance from original symplectic action plus
invariant normalized connection, not an extra supplied invariant
pencil condition. This is invariance of the true closed difference. -/
theorem actual_native_original_coupling_forms_invariant
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (i : ClosedSubmanifold F Z E M)
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (f : N→M) (hf : ContMDiff IZ IE ∞ f)
    (hEq : ∀ g z t,f (φ.action g z,t)=ψ.action g (f (z,t)))
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (g : G) :
    let β : Form F Z 2 := Form.pullback i.inclusion w.form
    let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
    let σ := actualNativeCouplingForm (δ:=δ) β α
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    Form.pullback a Γ=Γ ∧ Form.pullback a σ=σ := by
  dsimp only
  let β : Form F Z 2 := Form.pullback i.inclusion w.form
  let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
  let σ := actualNativeCouplingForm (δ:=δ) β α
  let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
  have hφ : ContMDiff IF IF ∞ (φ.action g) :=
    φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hψg : ContMDiff IE IE ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have ha : ContMDiff IH IH ∞ a := actual_native_cylinder_action_element_smooth φ g
  have hF : ContMDiff IH IE ∞ f := by rw [modelWithCornersSelf_prod]; exact hf
  have hβ : Form.pullback (φ.action g) β=β := by
    change Form.pullback (φ.action g) (Form.pullback i.inclusion w.form : Form F Z 2)=_
    rw [← actual_native_form_pullback_comp (φ.action g) i.inclusion hφ i.closedEmbedding.1.1 w.form,
      show i.inclusion ∘ φ.action g=ψ.action g ∘ i.inclusion from funext (hI g),
      actual_native_form_pullback_comp i.inclusion (ψ.action g) i.closedEmbedding.1.1 hψg w.form,
      hψ g]
  have hΓ : Form.pullback a Γ=Γ := by
    change Form.pullback a (Form.pullback f w.form : Form (F×ℝ) N 2)=_
    rw [← actual_native_form_pullback_comp a f ha hF w.form,
      show f ∘ a=ψ.action g ∘ f from funext (fun p => hEq g p.1 p.2),
      actual_native_form_pullback_comp f (ψ.action g) hF hψg w.form,hψ g]
  have hαg : Form.pullback (φ.action g) α=α :=
    actual_native_one_form_invariant_of_evaluation (φ.action g) α (hαInv g)
  have hSigma : Form.pullback a σ=σ :=
    actual_native_coupling_form_invariant_under_cylinder_action φ g β α hα hβ hαg
  exact ⟨hΓ,hSigma⟩

/-- The actual primitive input difference is invariant, not just the
cohomology class of its two summands. -/
theorem actual_native_original_coupling_difference_invariant
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (i : ClosedSubmanifold F Z E M)
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (f : N→M) (hf : ContMDiff IZ IE ∞ f)
    (hEq : ∀ g z t,f (φ.action g z,t)=ψ.action g (f (z,t)))
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (g : G) :
    let β : Form F Z 2 := Form.pullback i.inclusion w.form
    let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
    let σ := actualNativeCouplingForm (δ:=δ) β α
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    Form.pullback a (Γ-σ)=Γ-σ := by
  dsimp only
  have h := actual_native_original_coupling_forms_invariant ψ φ w hψ i hI f hf hEq α hα hαInv g
  rw [actual_native_form_pullback_sub,h.1,h.2]

#print axioms actual_native_cylinder_action_element_smooth
#print axioms actual_native_coupling_form_invariant_under_cylinder_action
#print axioms actual_native_original_coupling_forms_invariant
#print axioms actual_native_original_coupling_difference_invariant
end CannasHarness.Smooth.Ch30ActualCircleCoupling
