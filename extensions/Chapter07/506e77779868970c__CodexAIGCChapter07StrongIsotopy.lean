import CannasHarness.CodexAIGCChapter07IsotopyCylinder

/-! Cannas da Silva, §7.1 (printed p. 42 / PDF p. 50:b004,b008–b009):
strong isotopy implies isotopy via the ordinary cylinder homotopy formula.
The reversed parameter puts the endpoints in the V421 forward order. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set
open CannasHarness.Smooth.Ch26InvariantExtension
namespace CannasHarness.Smooth.Ch07Isotopy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E)

/-- Reverse the original cylinder parameter so that the new path starts at
(\rho_1^*\omega_1=\omega_0) and ends at (\rho_0^*\omega_1=\omega_1). -/
def reversedIsotopyMap (ρ : Isotopy E M) : ℝ × M → M :=
  fun tx ↦ ρ.atTime (1 - tx.1) tx.2

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem reversedIsotopyMap_smooth (ρ : Isotopy E M) :
    ContMDiff IC I₀ ∞ (reversedIsotopyMap ρ) := by
  let f : ℝ × M → M × ℝ := fun tx ↦ (tx.2, 1 - tx.1)
  let g : M × ℝ → M := fun pt ↦ ρ.atTime pt.2 pt.1
  have ht : ContDiff ℝ ∞ (fun t : ℝ ↦ 1-t) := contDiff_const.sub contDiff_id
  have hs : ContMDiff IC Iᵣ ∞ (fun tx : ℝ × M ↦ 1 - tx.1) :=
    (ht.contMDiff : ContMDiff Iᵣ Iᵣ ∞ (fun t : ℝ ↦ 1-t)).comp contMDiff_fst
  have hf : ContMDiff IC ((I₀).prod Iᵣ) ∞ f := contMDiff_snd.prodMk hs
  change ContMDiff IC I₀ ∞ (g ∘ f)
  exact ContMDiff.comp (f := f) (g := g) ρ.smooth hf

def reversedIsotopyPullback (ρ : Isotopy E M) (α : Form E M 2) (t : ℝ) : Form E M 2 :=
  Form.pullback (E := E) (F := E) (timeSlice (reversedIsotopyMap ρ) t) α

variable [FiniteDimensional ℝ E]

theorem reversedIsotopyPullback_zero (ρ : Isotopy E M) (w₀ w₁ : SymplecticForm E M)
    (h : IsSymplectomorphism w₀ w₁ (ρ.atTime 1)) :
    reversedIsotopyPullback ρ w₁.form 0 = w₀.form := by
  have he : timeSlice (reversedIsotopyMap ρ) 0 = (ρ.atTime 1 : M → M) := by
    funext p
    change ρ.atTime (1 - 0) p = ρ.atTime 1 p
    rw [sub_zero]
  unfold reversedIsotopyPullback
  rw [he]
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem reversedIsotopyPullback_one (ρ : Isotopy E M) (α : Form E M 2) :
    reversedIsotopyPullback ρ α 1 = α := by
  have he : timeSlice (reversedIsotopyMap ρ) 1 = id := by
    funext p
    change ρ.atTime (1 - 1) p = p
    rw [sub_self]
    exact ρ.starts p
  unfold reversedIsotopyPullback
  rw [he]
  ext p v
  simp only [Form.pullback, mfderiv_id, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem pullback_diffeomorph_nondegenerate (φ : M ≃ₘ⟮I₀,I₀⟯ M)
    (w : Form E M 2) (hw : w.IsNondegenerate) :
    (Form.pullback (E := E) (F := E) φ w).IsNondegenerate := by
  intro p u h
  let L : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ (φ p) := mfderiv I₀ I₀ φ p
  have hL : Function.Bijective L := by
    have H := φ.toOpenPartialHomeomorph_mdifferentiable (by simp)
    exact H.mfderiv_bijective (x := p) (Set.mem_univ p)
  have z : L u = 0 := by
    apply hw (φ p) (L u)
    intro v
    obtain ⟨v,rfl⟩ := hL.2 v
    have hvec : (fun i ↦ L (![u,v] i)) = ![L u,L v] := by
      funext i; fin_cases i <;> rfl
    have hv := h v
    change w (φ p) (fun i ↦ L (![u,v] i)) = 0 at hv
    rw [hvec] at hv
    exact hv
  exact hL.1 (z.trans L.map_zero.symm)

theorem reversedIsotopyPullback_isSymplectic (ρ : Isotopy E M)
    (w : SymplecticForm E M) (t : ℝ) :
    (reversedIsotopyPullback ρ w.form t).IsSymplectic := by
  let H := reversedIsotopyMap ρ
  have hH := reversedIsotopyMap_smooth ρ
  refine ⟨timeSlice_pullback_isSmooth H hH w.form w.isSymplectic.1 t,
    timeSlice_pullback_isClosed H hH w.form w.isSymplectic.1 w.isSymplectic.2.1 t, ?_⟩
  exact pullback_diffeomorph_nondegenerate (ρ.atTime (1-t)) w.form w.isSymplectic.2.2

omit [FiniteDimensional ℝ E] in
theorem reversedIsotopyPullback_isSmoothFamily (ρ : Isotopy E M)
    (α : Form E M 2) (hα : α.IsSmooth) (s : Set ℝ) :
    Form.IsSmoothFamily (reversedIsotopyPullback ρ α) s :=
  timeSlice_pullback_isSmoothFamily _ (reversedIsotopyMap_smooth ρ) α hα s


/-- The full ordinary difference is exact in every spatial chart, at every
real time, not merely equal at the endpoints or after restricting to a chart. -/
theorem reversedIsotopyPullback_cohomologous (ρ : Isotopy E M)
    (w : SymplecticForm E M) (t : ℝ) :
    Form.Cohomologous (reversedIsotopyPullback ρ w.form t)
      (reversedIsotopyPullback ρ w.form 0) :=
  timeSlice_pullback_cohomologous _ (reversedIsotopyMap_smooth ρ) w.form w.isSymplectic.1
    w.isSymplectic.2.1 0 t

/-- Explicit global smooth primitive of the actual exterior derivative.
This is the usual ordinary class invariance, with no support restriction. -/
theorem reversedIsotopyPullback_exact_intrinsic (ρ : Isotopy E M)
    (w : SymplecticForm E M) (t : ℝ) :
    ∃ β : Form E M 1, β.IsSmooth ∧ β.exteriorDerivative =
      reversedIsotopyPullback ρ w.form t - reversedIsotopyPullback ρ w.form 0 := by
  let H := reversedIsotopyMap ρ
  have hH := reversedIsotopyMap_smooth ρ
  exact ⟨manifoldCylinderPrimitive (E := E) H w.form 0 t,
    manifoldCylinderPrimitive_smooth H hH w.form w.isSymplectic.1 0 t,
    manifoldCylinderPrimitive_endpoint H hH w.form w.isSymplectic.1 w.isSymplectic.2.1 0 t⟩

/-- Cannas §7.1. Strong isotopy implies actual isotopy in its original
constant ordinary de Rham-class sense. No compactness assumption. -/
theorem stronglyIsotopic_implies_FormsIsotopic (w₀ w₁ : SymplecticForm E M)
    (h : StronglyIsotopic w₀ w₁) : FormsIsotopic w₀ w₁ := by
  obtain ⟨ρ,hρ⟩ := h
  have h0 := reversedIsotopyPullback_zero ρ w₀ w₁ hρ
  refine ⟨reversedIsotopyPullback ρ w₁.form, h0, reversedIsotopyPullback_one ρ w₁.form,
    reversedIsotopyPullback_isSmoothFamily ρ w₁.form w₁.isSymplectic.1 timeInterval, ?_⟩
  intro t _
  refine ⟨reversedIsotopyPullback_isSymplectic ρ w₁ t, ?_⟩
  rw [← h0]
  exact reversedIsotopyPullback_cohomologous ρ w₁ t

end CannasHarness.Smooth.Ch07Isotopy
