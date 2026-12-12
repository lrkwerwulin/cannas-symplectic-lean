import CannasHarness.Chapter30ActualNativeInversePencilSection
import CannasHarness.Chapter30ActualCircleInvariantRelativeData

/-! Actual signed comparison field on the native circle cylinder.
The original moment and original zero section are preserved
infinitesimally, and true covariance follows from the actual
invariant forms, not from an invariant cutoff hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativePullback

variable {δ : ℝ} {G E Z M F : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "IT" => ModelWithCorners.prod IR IH
local notation "N" => Z×nativeMomentInterval δ
local notation "Alt2" => ((F×ℝ) [⋀^Fin 2]→L[ℝ] ℝ)

local instance (priority := 10) signedMoserCylinderProduct : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)

variable [IsManifold 𝓘(ℝ,F) ∞ Z]
local instance signedMoserCylinderManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_native_circle_action_jet_surjective (φ : SmoothAction ℝ G F Z) (g : G) (p : N) :
    Function.Surjective
      (show (F×ℝ)→L[ℝ] (F×ℝ) from
        mfderiv IH IH ((actualNativeCircleCylinderAction (δ:=δ) φ).action g) p) := by
  let ψ := actualNativeCircleCylinderAction (δ:=δ) φ
  let a := ψ.action g
  let b := ψ.action g⁻¹
  have hp : b (a p)=p :=
    (ψ.mul g⁻¹ g p).symm.trans (by rw [inv_mul_cancel,ψ.one])
  have hab : a ∘ b=id := by
    funext x
    change a (b x)=x
    exact (ψ.mul g g⁻¹ x).symm.trans (by rw [mul_inv_cancel,ψ.one])
  let D : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH a p
  let Q : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH b (a p)
  have hD' : (show (F×ℝ)→L[ℝ] (F×ℝ) from mfderiv IH IH (a ∘ b) (a p))=
      (show (F×ℝ)→L[ℝ] (F×ℝ) from mfderiv IH IH a (b (a p))).comp Q :=
    mfderiv_comp _ ((actual_native_cylinder_action_element_smooth φ g).mdifferentiableAt (by simp))
      ((actual_native_cylinder_action_element_smooth φ g⁻¹).mdifferentiableAt (by simp))
  rw [hab,mfderiv_id,hp] at hD'
  intro u
  exact ⟨Q u,(congrArg (fun L : (F×ℝ)→L[ℝ] (F×ℝ) => L u) hD').symm⟩

variable [FiniteDimensional ℝ F]

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_native_circle_signed_pencil_field_equivariant
    (φ : SmoothAction ℝ G F Z) (g : G) (A B : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (s : ℝ) (p : N)
    (hnd : actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine A B s p))
    (hnd' : actualNativeLeftNondegenerate
      (show Alt2 from actualNativeCouplingAffine A B s ((actualNativeCircleCylinderAction (δ:=δ) φ).action g p)))
    (hP : Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g) P=P)
    (hQ : Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g)
      (actualNativeCouplingAffine A B s)=actualNativeCouplingAffine A B s) :
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    let D : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH a p
    (show F×ℝ from actualNativeSignedPencilField A B P s (a p))=
      D (actualNativeSignedPencilField A B P s p) := by
  dsimp only
  let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
  let D : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH a p
  let Q := actualNativeCouplingAffine A B s
  let Y : F×ℝ := actualNativeSignedPencilField A B P s p
  symm
  apply actual_native_signed_pencil_solution_unique A B P s (a p) hnd' (D Y)
  intro v
  obtain ⟨u,rfl⟩ := actual_native_circle_action_jet_surjective φ g p v
  have hQ₀ := congrArg (fun C : Form (F×ℝ) N 2 => Form.eval₂ C p Y u) hQ
  have hP₀ := congrArg (fun C : Form (F×ℝ) N 1 => Form.eval₁ C p u) hP
  rw [actual_native_form_eval₂_pullback] at hQ₀
  rw [actual_native_form_eval₁_pullback] at hP₀
  change Form.eval₂ Q (a p) (D Y) (D u)=-Form.eval₁ P (a p) (D u)
  rw [hQ₀,hP₀]
  exact actual_native_signed_pencil_contraction A B P s p hnd u

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
/-- Actual zero moment derivative, and the extra self-pairing
vanishing required for the closed spacetime form. -/
theorem actual_native_circle_signed_pencil_field_horizontal
    (A B : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (s : ℝ) (p : N) (J : F×ℝ)
    (hnd : actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine A B s p))
    (hQ : ∀ v : F×ℝ, Form.eval₂ (actualNativeCouplingAffine A B s) p J v=v.2)
    (hP : Form.eval₁ P p J=0) :
    let Y : F×ℝ := actualNativeSignedPencilField A B P s p
    Y.2=0 ∧ Form.eval₁ P p Y=0 := by
  dsimp only
  let Y : F×ℝ := actualNativeSignedPencilField A B P s p
  let C : Alt2 := actualNativeCouplingAffine A B s p
  have hNeg (v : F×ℝ) : C ![Y,v]= -Form.eval₁ P p v :=
    actual_native_signed_pencil_contraction A B P s p hnd v
  have hj := hNeg J
  rw [hP,neg_zero] at hj
  have hy : nativePairContraction C Y Y=0 := nativePairContraction_self C Y
  rw [nativePairContraction_eval,hNeg,neg_eq_zero] at hy
  refine ⟨?_,hy⟩
  have ha : C ![J,Y] = -C ![Y,J] := by
    rw [← nativePairContraction_eval,← nativePairContraction_eval,nativePairContraction_swap]
  exact (hQ Y).symm.trans (ha.trans (by rw [hj,neg_zero]))

/-- The book-time pencil goes from the literal model at 0 to the
pulled original at 1. The original affine helper lists Γ first, so
its time is 1−s in these definitions. -/
def actualNativeOriginalRelativeMoserField
    (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (s : ℝ) (p : N) : TangentSpace IH p :=
  actualNativeSignedPencilField Γ σ P (1-s) p

variable [CompleteSpace F]

theorem actual_native_original_relative_moser_field_smoothOn
    (Γ σ : Form (F×ℝ) N 2) (hΓ : Γ.IsSmooth) (hσ : σ.IsSmooth)
    (P : Form (F×ℝ) N 1) (hP : P.IsSmooth) :
    ContMDiffOn IT (IH).tangent ∞ (fun q : ℝ×N =>
      (⟨q.2,actualNativeOriginalRelativeMoserField Γ σ P q.1 q.2⟩ : TangentBundle IH N))
      {q : ℝ×N | actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine Γ σ (1-q.1) q.2)} := by
  let g : ℝ×N→ℝ×N := fun q => (1-q.1,q.2)
  have hg : ContMDiff IT IT ∞ g := (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  exact (actual_native_signed_pencil_field_smoothOn Γ σ hΓ hσ P hP).comp hg.contMDiffOn
    (fun _ h => h)

#print axioms actual_native_circle_action_jet_surjective
#print axioms actual_native_circle_signed_pencil_field_equivariant
#print axioms actual_native_circle_signed_pencil_field_horizontal
#print axioms actual_native_original_relative_moser_field_smoothOn
end CannasHarness.Smooth.Ch30ActualCircleCoupling
