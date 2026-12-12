import CannasHarness.Chapter25ActualHW19ProductSymplectic
import CannasHarness.CodexAIGCMomentMaps

/-! Cannas Homework 19 (1) on the actual product manifold. Both actions
are arbitrary, and the original covectors are added without a sign change. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff CannasHarness.Smooth.Ch25HW19
open ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch25HW19

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,E × F)

private theorem pullback_eval₂ (f : M → N) (A : Form F N 2) (p : M) (u v : E) :
    Form.eval₂ (Form.pullback f A) p u v = Form.eval₂ A (f p)
      (mfderiv IE IF f p u) (mfderiv IE IF f p v) := by
  simp only [Form.eval₂, Form.pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (A (f p))
  funext i
  fin_cases i <;> rfl

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The literal diagonal action, with joint smoothness and the group laws. -/
def actualDiagonalAction (ψ : SmoothAction D G E M) (φ : SmoothAction D G F N) :
    SmoothAction D G (E × F) (M × N) where
  action g p := (ψ.action g p.1, φ.action g p.2)
  one p := Prod.ext (ψ.one p.1) (φ.one p.2)
  mul g h p := Prod.ext (ψ.mul g h p.1) (φ.mul g h p.2)
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact (ψ.smooth.comp (contMDiff_fst.prodMk contMDiff_snd.fst)).prodMk
      (φ.smooth.comp (contMDiff_fst.prodMk contMDiff_snd.snd))

/-- The literal continuous dual sum on the original product, not pointwise
scalar data awaiting a linear/equivariant lift. -/
def actualDiagonalMoment (μ : M → D →L[ℝ] ℝ) (ν : N → D →L[ℝ] ℝ) :
    M × N → D →L[ℝ] ℝ := fun p => μ p.1 + ν p.2

/-- The actual orbit-map derivative provides both components of the
fundamental vector field, for every identity tangent vector. -/
theorem actualDiagonalFundamental (ψ : SmoothAction D G E M) (φ : SmoothAction D G F N)
    (X : TangentSpace ID (1 : G)) (p : M × N) :
    (actualDiagonalAction ψ φ).fundamental X p =
      (ψ.fundamental X p.1, φ.fundamental X p.2) := by
  have hψ : ContMDiff ID IE ∞ (fun g : G => ψ.action g p.1) :=
    ψ.smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := p.1)))
  have hφ : ContMDiff ID IF ∞ (fun g : G => φ.action g p.2) :=
    φ.smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := p.2)))
  unfold SmoothAction.fundamental
  rw [modelWithCornersSelf_prod]
  change mfderiv ID (ModelWithCorners.prod IE IF) (fun g : G => (ψ.action g p.1, φ.action g p.2)) 1 X = _
  erw [mfderiv_prodMk (hψ.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The diagonal action preserves the actual product symplectic form. -/
theorem actualDiagonalAction_isSymplectic
    {ψ : SmoothAction D G E M} {φ : SmoothAction D G F N}
    {w : SymplecticForm E M} {z : SymplecticForm F N}
    (hψ : ψ.IsSymplectic w) (hφ : φ.IsSymplectic z) :
    (actualDiagonalAction ψ φ).IsSymplectic (actualProductSymplectic w z) := by
  intro g
  let a := ψ.action g
  let b := φ.action g
  let A := (actualDiagonalAction ψ φ).action g
  let W := (actualProductSymplectic w z).form
  have ha : ContMDiff IE IE ∞ a :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hb : ContMDiff IF IF ∞ b :=
    φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have heval (p : M × N) (u v : E × F) :
      Form.eval₂ (Form.pullback A W) p u v = Form.eval₂ W p u v := by
    have hD : (mfderiv IP IP A p : E × F →L[ℝ] E × F) =
        (mfderiv IE IE a p.1).prodMap (mfderiv IF IF b p.2) := by
      rw [modelWithCornersSelf_prod]
      exact mfderiv_prodMap (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
    have h₁ := congrArg (fun f : Form E M 2 => Form.eval₂ f p.1 u.1 v.1) (hψ g)
    have h₂ := congrArg (fun f : Form F N 2 => Form.eval₂ f p.2 u.2 v.2) (hφ g)
    rw [pullback_eval₂, hD]
    change Form.eval₂ (actualProductSymplectic w z).form (A p) _ _ =
      Form.eval₂ (actualProductSymplectic w z).form p _ _
    rw [actualProductSymplectic_eval₂, actualProductSymplectic_eval₂]
    rw [pullback_eval₂] at h₁ h₂
    exact congrArg₂ (· + ·) h₁ h₂
  funext p
  ext vs
  have he : ![vs 0, vs 1] = vs := by
    funext i
    fin_cases i <;> rfl
  simpa only [Form.eval₂, he] using heval p (vs 0) (vs 1)


/-- The original Hamiltonian differential equation and inverse-adjoint
equivariance for the stated sum, with the book's positive convention. -/
theorem actualDiagonalSum_isMomentMap
    {ψ : SmoothAction D G E M} {φ : SmoothAction D G F N}
    {w : SymplecticForm E M} {z : SymplecticForm F N}
    {μ : M → D →L[ℝ] ℝ} {ν : N → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) (hν : IsMomentMap φ z ν) :
    IsMomentMap (actualDiagonalAction ψ φ) (actualProductSymplectic w z)
      (actualDiagonalMoment μ ν) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [modelWithCornersSelf_prod]
    exact (hμ.smooth.comp contMDiff_fst).add (hν.smooth.comp contMDiff_snd)
  · intro X p v
    have h₁ : ContMDiff IE IR ∞ (fun p : M => μ p X) :=
      hμ.smooth.clm_apply contMDiff_const
    have h₂ : ContMDiff IF IR ∞ (fun p : N => ν p X) :=
      hν.smooth.clm_apply contMDiff_const
    rw [actualDiagonalFundamental, actualProductSymplectic_eval₂, modelWithCornersSelf_prod]
    change mfderiv (ModelWithCorners.prod IE IF) IR
      (((fun q : M => μ q X) ∘ Prod.fst) + ((fun q : N => ν q X) ∘ Prod.snd)) p v = _
    erw [mfderiv_add ((h₁.comp contMDiff_fst).mdifferentiableAt (by simp))
      ((h₂.comp contMDiff_snd).mdifferentiableAt (by simp)),
      mfderiv_comp p (h₁.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
      mfderiv_comp p (h₂.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
      mfderiv_fst, mfderiv_snd]
    exact congrArg₂ (fun a b : ℝ => a + b) (hμ.hamiltonian X p.1 v.1) (hν.hamiltonian X p.2 v.2)
  · intro g p X
    change μ (ψ.action g p.1) X + ν (φ.action g p.2) X =
      μ p.1 (adjointAtOne g⁻¹ X) + ν p.2 (adjointAtOne g⁻¹ X)
    rw [hμ.equivariant, hν.equivariant]

/-- Homework 19 (1), for any supplied factor moment maps. -/
theorem actualDiagonalHamiltonianWithSum
    {ψ : SmoothAction D G E M} {φ : SmoothAction D G F N}
    {w : SymplecticForm E M} {z : SymplecticForm F N}
    {μ : M → D →L[ℝ] ℝ} {ν : N → D →L[ℝ] ℝ}
    (hψ : ψ.IsSymplectic w) (hφ : φ.IsSymplectic z)
    (hμ : IsMomentMap ψ w μ) (hν : IsMomentMap φ z ν) :
    (actualDiagonalAction ψ φ).IsSymplectic (actualProductSymplectic w z) ∧
      IsMomentMap (actualDiagonalAction ψ φ) (actualProductSymplectic w z)
        (fun p => μ p.1 + ν p.2) :=
  ⟨actualDiagonalAction_isSymplectic hψ hφ, actualDiagonalSum_isMomentMap hμ hν⟩

theorem actualDiagonalAction_isHamiltonian
    {ψ : SmoothAction D G E M} {φ : SmoothAction D G F N}
    {w : SymplecticForm E M} {z : SymplecticForm F N}
    (hψ : ψ.IsHamiltonian w) (hφ : φ.IsHamiltonian z) :
    (actualDiagonalAction ψ φ).IsHamiltonian (actualProductSymplectic w z) := by
  obtain ⟨hψ, μ, hμ⟩ := hψ
  obtain ⟨hφ, ν, hν⟩ := hφ
  obtain ⟨hW, hsum⟩ := actualDiagonalHamiltonianWithSum hψ hφ hμ hν
  exact ⟨hW, _, hsum⟩

#print axioms actualDiagonalAction
#print axioms actualDiagonalFundamental
#print axioms actualDiagonalAction_isSymplectic
#print axioms actualDiagonalSum_isMomentMap
#print axioms actualDiagonalHamiltonianWithSum
#print axioms actualDiagonalAction_isHamiltonian
end CannasHarness.Smooth.Ch25HW19
