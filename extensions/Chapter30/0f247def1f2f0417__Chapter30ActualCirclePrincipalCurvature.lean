import CannasHarness.Chapter30ActualNativeCouplingForm
import CannasHarness.Chapter30ActualNativePullbackAlgebra
import CannasHarness.CodexAIGCUnnumbered25BasicSmoothDescent

/-! The actual curvature of the book's normalized real circle
connection is descended, not stipulated. Its unique descendant on
the native quotient is smooth and closed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch25BasicDescent Ch25InvariantWedge Ch16LocalExteriorCalculus Ch27NativePullback

section FormAlgebra
variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]

/-- Exact pointwise calibration of the linear coefficient under
the real principal projection pullback. -/
theorem actual_native_form_pullback_const_smul {k : ℕ} (f : X→Y) (c : ℝ) (β : Form F Y k) :
    (Form.pullback f (c • β) : Form E X k)=c • (Form.pullback f β : Form E X k) := by
  funext z
  ext v
  rfl

theorem actual_native_form_exterior_of_closed {k : ℕ} (β : Form E X k) (hβ : β.IsClosed) :
    Form.exteriorDerivative β=0 := by
  funext p
  let c := chartAt E p
  let L : E→L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  have hz := hβ p (c p) (c.map_source (mem_chart_source E p))
  change (extDerivWithin (Form.inChart β p) c.target (c p)).compContinuousLinearMap L=0
  rw [hz]
  ext v
  rfl

theorem actual_native_form_const_smul_smooth_closed {k : ℕ} (c : ℝ)
    (β : Form E X k) (hs : β.IsSmooth) (hc : β.IsClosed) :
    (c • β).IsSmooth ∧ (c • β).IsClosed := by
  have he (p : X) : Form.inChart (c • β) p=c • Form.inChart β p := by
    funext y
    ext v
    rfl
  constructor
  · intro p
    rw [he]
    exact (hs p).const_smul c
  · intro p y hy
    rw [he]
    change extDerivWithin (fun x => c • Form.inChart β p x) (chartAt E p).target y=0
    rw [extDerivWithin_fun_smul c (Form.inChart β p) ((chartAt E p).open_target.uniqueDiffOn y hy),
      hc p y hy,smul_zero]

end FormAlgebra

section Curvature

variable {G F B Z H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
  {φ : SmoothAction ℝ G F Z} {π : Z→B}
local notation "IF" => 𝓘(ℝ,F)

/-- On the genuine principal circle quotient, a smooth invariant
normalized connection has a unique closed smooth curvature form.
The vertical directions are derived from principal triviality;
horizontality is proved for the actual exterior derivative and
all original Lie directions. -/
theorem actual_circle_principal_curvature_exists_unique
    (hπ : IsPrincipalBundle (F:=H) φ π)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    ∃! β : Form H B 2, β.IsSmooth ∧ β.IsClosed ∧
      (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α := by
  have hBasic : IsBasicTwoForm (F:=H) φ π (Form.exteriorDerivative α) := by
    refine ⟨exteriorDerivative_isSmooth α hα,?_,?_⟩
    · intro z u v hu
      have ha : u ∈ range (fun X : ℝ => φ.fundamental X z) :=
        (Ch25ConnectionAffine.fundamental_image_eq_vertical φ π hπ z).symm ▸ hu
      obtain ⟨X,rfl⟩ := ha
      exact actual_circle_curvature_annihilates_fundamental φ α hα hNorm hInv z X v
    · intro g
      have hi : (Form.pullback (φ.action g) α : Form F Z 1)=α :=
        actual_native_one_form_invariant_of_evaluation (φ.action g) α (hInv g)
      rw [← actual_native_form_exterior_pullback (φ.action g) (Ch25GaugeAction.action_map_contMDiff φ g) α hα,hi]
  obtain ⟨β,⟨hs,hβ⟩,hUnique⟩ := basicTwoForm_exists_smoothDescended hπ hBasic
  have hζ : Form.exteriorDerivative β=0 := by
    apply principalFormPullback_injective hπ 3
    rw [← actual_native_form_exterior_pullback π hπ.projection_smooth β hs,hβ,
      actual_native_form_exterior_of_closed _ (exteriorDerivative_isClosed α hα)]
    funext z
    ext v
    rfl
  refine ⟨β,⟨hs,native_closed_of_exterior_zero β hs (congrFun hζ),hβ⟩,?_⟩
  intro γ hγ
  exact hUnique γ ⟨hγ.1,hγ.2.2⟩

end Curvature

#print axioms actual_native_form_pullback_const_smul
#print axioms actual_native_form_exterior_of_closed
#print axioms actual_native_form_const_smul_smooth_closed
#print axioms actual_circle_principal_curvature_exists_unique
end CannasHarness.Smooth.Ch30ActualCircleCoupling
