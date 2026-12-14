import CannasHarness.Chapter30ActualCoisotropicMomentNormalization

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace OriginalMomentNormalizationRAW
open CannasHarness.Smooth CannasHarness.Smooth.Ch30OriginalMomentComparison

section Original
variable {D G M N Z : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [TopologicalSpace N]
local notation "Efour" => EuclideanSpace ℝ (Fin 4)
local notation "I" => 𝓘(ℝ,Efour)
variable [ChartedSpace Efour M] [ChartedSpace Efour N] [IsManifold I ∞ M] [IsManifold I ∞ N]
/-- Re-express the exact terminal clause using only literal original
opens, group action, two-form pullback and covector evaluations. -/
theorem literal_anchored_neighborhoods
    (a : SmoothAction D G Efour M) (b : SmoothAction D G Efour N)
  (U : Opens M) (V : Opens N) (φ : Diffeomorph I I U V ∞)
  (ω₀ : SymplecticForm Efour M) (ω₁ : SymplecticForm Efour N)
  (μ₀ : M→D→L[ℝ]ℝ) (μ₁ : N→D→L[ℝ]ℝ)
  (i₀ : Z→M) (i₁ : Z→N)
    (hU : ∀ (g : G) (p : U), a.action g p.val ∈ U)
    (hEqv : ∀ (g : G) (p : U), (φ ⟨a.action g p.val,hU g p⟩).val = b.action g (φ p).val)
    (hμ₀ : IsMomentMap a ω₀ μ₀) (hμ₁ : IsMomentMap b ω₁ μ₁)
    (hω : Form.pullback (E:=Efour) (F:=Efour) (fun p : U ↦ (φ p).val) ω₁.form =
      Form.pullback (E:=Efour) (F:=Efour) (Subtype.val : U→M) ω₀.form)
    (hZ₀ : ∀ z : Z, i₀ z ∈ U)
    (hZ : ∀ z : Z, (φ ⟨i₀ z,hZ₀ z⟩).val = i₁ z)
    (hMuZ : ∀ z : Z, μ₀ (i₀ z) = μ₁ (i₁ z)) :
    ∃ (W₀ : Opens M) (W₁ : Opens N) (d : Diffeomorph I I W₀ W₁ ∞)
      (hw₀ : ∀ z : Z, i₀ z ∈ W₀),
      (∀ z : Z, i₁ z ∈ W₁ ∧ (d ⟨i₀ z,hw₀ z⟩).val = i₁ z) ∧
      (∀ p : W₀, ∀ v : D, μ₁ (d p).val v = μ₀ p.val v) ∧
      (∀ p : U, p.val ∈ W₀ ↔ μ₀ p.val = μ₁ (φ p).val) ∧
      (∀ q : V, q.val ∈ W₁ ↔ μ₀ (φ.symm q).val = μ₁ q.val) ∧
      Form.pullback (E:=Efour) (F:=Efour) (d : W₀→W₁)
        (Form.pullback (E:=Efour) (F:=Efour) (Subtype.val : W₁→N) ω₁.form) =
        Form.pullback (E:=Efour) (F:=Efour) (Subtype.val : W₀→M) ω₀.form := by
  obtain ⟨A⟩ := exists_actual_original_coisotropic_moment_normalization
    a b U V φ ω₀ ω₁ μ₀ μ₁ i₀ i₁ hU hEqv hμ₀ hμ₁ hω hZ₀ hZ hMuZ
  exact ⟨A.source,A.target,A.d,A.anchor_source,fun z ↦ ⟨A.anchor_target z,A.anchor_eq z⟩,
    fun p v ↦ congrArg (fun l : D→L[ℝ]ℝ ↦ l v) (A.moment p),
    fun p ↦ (A.source_eq p).trans eq_comm,fun q ↦ (A.target_eq q).trans eq_comm,A.form⟩

end Original

/-- A topology calibration only: one anchor cannot fix the value in a
different component, even for an everywhere locally constant error. -/
theorem two_disconnected_components_one_anchor :
    let f : Bool→ℤ := fun b ↦ if b then 1 else 0
    let g : Bool→ℤ := 0
    IsClopen {b : Bool | f b = g b} ∧ f false = g false ∧ f true ≠ g true := by
  dsimp
  exact ⟨actual_agreement_isClopen (fun b : Bool ↦ if b then (1:ℤ) else 0) 0
    (IsLocallyConstant.of_discrete _),rfl,by decide⟩

#print axioms literal_anchored_neighborhoods
#print axioms two_disconnected_components_one_anchor
end OriginalMomentNormalizationRAW
