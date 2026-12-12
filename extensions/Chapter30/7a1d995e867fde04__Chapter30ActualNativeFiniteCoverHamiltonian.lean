import CannasHarness.Chapter27NativeSmoothClosedPullback
import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Once an actual native local diffeomorphism is available the
pullback of the original form is canonically symplectic. For a
genuine equivariant lift, the upstairs Hamiltonian and its
differential equation are constructed, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2220000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume
open Ch27NativePullback

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem actual_cover_native_form_pullback_eval₂ (q : M→N) (A : Form F N 2)
    (p : M) (u v : E) :
    Form.eval₂ (Form.pullback (E:=E) q A) p u v =
      Form.eval₂ A (q p) ((mfderiv IE IF q p : E→L[ℝ]F) u) ((mfderiv IE IF q p : E→L[ℝ]F) v) := by
  let L : E→L[ℝ]F := mfderiv IE IF q p
  change A (q p) (L ∘ (![u,v] : Fin 2→E))=A (q p) ![L u,L v]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem actual_native_local_diff_pullback_isSymplectic
    (q : M→N) (hq : IsLocalDiffeomorph IE IF ∞ q) (w : SymplecticForm F N) :
    (Form.pullback (E:=E) q w.form).IsSymplectic := by
  refine ⟨native_pullback_smooth q hq.contMDiff w.form w.isSymplectic.1,
    native_pullback_closed q hq.contMDiff w.form w.isSymplectic.1 w.isSymplectic.2.1,?_⟩
  intro p u h
  change E at u
  change (∀ v : E, Form.eval₂ (Form.pullback (E:=E) (F:=F) q w.form) p u v=0) at h
  let L : E ≃L[ℝ] F := hq.mfderivToContinuousLinearEquiv (by simp) p
  have hu : L u=0 := by
    apply w.isSymplectic.2.2 (q p) (L u)
    intro z
    obtain ⟨v,rfl⟩ := L.surjective z
    change Form.eval₂ w.form (q p) ((mfderiv IE IF q p : E→L[ℝ]F) (u:E)) ((mfderiv IE IF q p : E→L[ℝ]F) v)=0
    exact (actual_cover_native_form_pullback_eval₂ (E:=E) (F:=F) q w.form p u v).symm.trans (h v)
  exact L.injective (hu.trans (map_zero L).symm)

def actualNativeLocalDiffPullbackSymplectic
    (q : M→N) (hq : IsLocalDiffeomorph IE IF ∞ q) (w : SymplecticForm F N) :
    SymplecticForm E M :=
  ⟨Form.pullback q w.form,actual_native_local_diff_pullback_isSymplectic q hq w⟩

theorem actualNativeLocalDiffPullbackSymplectic_form
    (q : M→N) (hq : IsLocalDiffeomorph IE IF ∞ q) (w : SymplecticForm F N) :
    (actualNativeLocalDiffPullbackSymplectic q hq w).form=Form.pullback q w.form := rfl

section Composition
variable {B P : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace P] [ChartedSpace B P] [IsManifold 𝓘(ℝ,B) ∞ P]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] [IsManifold 𝓘(ℝ,B) ∞ P] in
theorem actual_native_cover_form_pullback_comp {k : ℕ}
    (f : M→N) (g : N→P) (hf : ContMDiff IE IF ∞ f)
    (hg : ContMDiff IF 𝓘(ℝ,B) ∞ g) (A : Form B P k) :
    Form.pullback (E:=E) (F:=B) (g ∘ f) A = Form.pullback (E:=E) (F:=F) f (Form.pullback (E:=F) (F:=B) g A) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change A (g (f p)) ((mfderiv IE 𝓘(ℝ,B) (g∘f) p : E→L[ℝ]B) ∘ v)=
    A (g (f p)) ((mfderiv IF 𝓘(ℝ,B) g (f p) : F→L[ℝ]B) ∘ (mfderiv IE IF f p : E→L[ℝ]F) ∘ v)
  rw [mfderiv_comp p (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  rfl
end Composition

section Moment
variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
local notation "ID" => 𝓘(ℝ,D)
local notation "TD" => D→L[ℝ]ℝ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem actual_native_equivariant_cover_fundamental
    (ψ : SmoothAction D G E M) (φ : SmoothAction D G F N)
    (q : M→N) (hq : ContMDiff IE IF ∞ q)
    (hEq : ∀ g p,q (ψ.action g p)=φ.action g (q p)) (X : D) (p : M) :
    (mfderiv IE IF q p : E→L[ℝ]F) (ψ.fundamental X p) = φ.fundamental X (q p) := by
  let a : G→M := fun g => ψ.action g p
  let b : G→N := fun g => φ.action g (q p)
  have ha : ContMDiff ID IE ∞ a := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have he : q ∘ a=b := funext fun g => hEq g p
  have h1 : a 1=p := ψ.one p
  have h := mfderiv_comp (1:G) (hq.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
  rw [he,h1] at h
  exact (congrArg (fun L : D→L[ℝ]F=>L X) h).symm

theorem actual_native_symplectic_cover_lifts_original_hamiltonian
    (ψ : SmoothAction D G E M) (φ : SmoothAction D G F N)
    (q : M→N) (hq : IsLocalDiffeomorph IE IF ∞ q)
    (hEq : ∀ g p,q (ψ.action g p)=φ.action g (q p))
    (w : SymplecticForm F N) (hSym : φ.IsSymplectic w)
    (μ : N→TD) (hμ : IsMomentMap φ w μ) :
    ψ.IsSymplectic (actualNativeLocalDiffPullbackSymplectic q hq w) ∧
      IsMomentMap ψ (actualNativeLocalDiffPullbackSymplectic q hq w) (μ ∘ q) := by
  have hQ := hq.contMDiff
  constructor
  · intro a
    have hA : ContMDiff IE IE ∞ (ψ.action a) := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have hB : ContMDiff IF IF ∞ (φ.action a) := φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have h : q ∘ ψ.action a=φ.action a ∘ q := funext fun p => hEq a p
    change Form.pullback (ψ.action a) (Form.pullback q w.form)=Form.pullback q w.form
    rw [←actual_native_cover_form_pullback_comp _ _ hA hQ,h,
      actual_native_cover_form_pullback_comp _ _ hQ hB,hSym a]
  · refine ⟨hμ.smooth.comp hQ,?_,?_⟩
    · intro X p v
      change D at X
      change E at v
      let u : N→ℝ := fun r => μ r X
      let A : TD→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ X
      have hu : ContMDiff IF 𝓘(ℝ,ℝ) ∞ u := A.contMDiff.comp hμ.smooth
      have hd := mfderiv_comp p (hu.mdifferentiableAt (by simp)) (hQ.mdifferentiableAt (by simp))
      change (mfderiv IE 𝓘(ℝ,ℝ) (u ∘ q) p : E→L[ℝ]ℝ) v =
        Form.eval₂ (Form.pullback q w.form) p (ψ.fundamental X p) v
      rw [hd]
      change (mfderiv IF 𝓘(ℝ,ℝ) u (q p) : F→L[ℝ]ℝ) ((mfderiv IE IF q p : E→L[ℝ]F) (v:E)) =
        Form.eval₂ (Form.pullback q w.form) p (ψ.fundamental X p) v
      rw [actual_cover_native_form_pullback_eval₂,
        actual_native_equivariant_cover_fundamental ψ φ q hQ hEq (X:D) p]
      exact hμ.hamiltonian X (q p) _
    · intro g p X
      change μ (q (ψ.action g p)) X=μ (q p) (adjointAtOne (D:=D) g⁻¹ X)
      rw [hEq]
      exact hμ.equivariant g (q p) X

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold IE ∞ M] [IsManifold IF ∞ N] in
theorem actual_native_finite_cover_moment_regular_iff
    (q : M→N) (hq : IsLocalDiffeomorph IE IF ∞ q)
    (μ : N→TD) (hμ : ContMDiff IF 𝓘(ℝ,TD) ∞ μ) (p : M) :
    Surjective (mfderiv IE 𝓘(ℝ,TD) (μ∘q) p : E→L[ℝ]TD) ↔
    Surjective (mfderiv IF 𝓘(ℝ,TD) μ (q p) : F→L[ℝ]TD) := by
  let L : E ≃L[ℝ] F := hq.mfderivToContinuousLinearEquiv (by simp) p
  have hL : (mfderiv IE IF q p : E→L[ℝ]F)=L.toContinuousLinearMap := rfl
  rw [mfderiv_comp p (hμ.mdifferentiableAt (by simp)) (hq.mdifferentiable (by simp) p),hL]
  let T : F→L[ℝ]TD := mfderiv IF 𝓘(ℝ,TD) μ (q p)
  change Surjective (fun x : E=>T (L x)) ↔ Surjective T
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h y
    exact ⟨L x,hx⟩
  · exact fun h => h.comp L.surjective
end Moment

#print axioms actual_cover_native_form_pullback_eval₂
#print axioms actual_native_local_diff_pullback_isSymplectic
#print axioms actualNativeLocalDiffPullbackSymplectic
#print axioms actual_native_cover_form_pullback_comp
#print axioms actual_native_equivariant_cover_fundamental
#print axioms actual_native_symplectic_cover_lifts_original_hamiltonian
#print axioms actual_native_finite_cover_moment_regular_iff
end CannasHarness.Smooth.Ch30FiniteCoverVolume
