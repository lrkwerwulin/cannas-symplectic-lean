import CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen
import CannasHarness.Chapter28ActualInvariantComparisonOrbitGerm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedEndpointOrbitGerm
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeSaturatedMomentComparison
open CannasHarness.Chapter28ActualInvariantComparisonOrbitGerm
open CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen

variable {D E F G M N V L H : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Only expose the original smooth action as a MulAction; no change
of the actual maps or the inherited native topology. -/
@[implicit_reducible] def actualNativeMomentComparisonMulAction (a : SmoothAction D G E M) : MulAction G M :=
  { smul := a.action, one_smul := a.one, mul_smul := a.mul }

/-- An actual connected invariant symplectic endpoint for the
marked factor actions gives the full original moment-orbit germ.
The SAME original group element must be represented by the marked
factors on both sides. Native moment matching and the original
local fiber statement are conclusions, not assumed hypotheses. -/
theorem exists_actualMarkedEndpointOrbitGerm
    (a : SmoothAction D G E M) (b : SmoothAction D G F N)
    (a₀ : L→H→M→M) (a₁ : L→H→N→N)
    (hMark : ∀ g : G,∃ (l : L)(h : H),a.action g=a₀ l h ∧ b.action g=a₁ l h)
    (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
    (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ)
    (hμ : IsMomentMap a Ω μ) (hν : IsMomentMap b Ψ ν)
    (U : Opens M) (W : Opens N) (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) U W ∞)
    (hConn : IsPreconnected (U:Set M))
    (hU : ∀(l : L)(h : H)(x : U),a₀ l h x.val∈U)
    (hE : ∀(l : L)(h : H)(x : U)(hx : a₀ l h x.val∈U),
      (e ⟨a₀ l h x.val,hx⟩:N)=a₁ l h (e x))
    (hForm : Form.pullback (E:=E) (F:=F) (fun x : U↦(e x:N)) Ψ.form=
      Form.pullback (E:=E) (F:=E) (Subtype.val:U→M) Ω.form)
    (r : (D→L[ℝ]ℝ)→V) (p : U) (hBase : ν (e p:N)=μ p.val)
    (hFiber : ∀ y : N,r (ν y)=r (μ p.val)→∃g : G,b.action g (e p)=y) :
    letI := actualNativeMomentComparisonMulAction a
    letI := actualNativeMomentComparisonMulAction b
    Nonempty (ActualLocalMomentOrbitGerm (G:=G) (r∘μ) (r∘ν) Ω.form Ψ.form (r (μ p.val))) := by
  letI := actualNativeMomentComparisonMulAction a
  letI := actualNativeMomentComparisonMulAction b
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConn
  let f : U→N := fun x↦(e x:N)
  have hU' (g : G)(x : U) : a.action g x.val∈U := by
    obtain ⟨l,h,ha,_hb⟩ := hMark g
    rw [ha]
    exact hU l h x
  have hE' (g : G)(x : U)(hx : a.action g x.val∈U) :
      (e ⟨a.action g x.val,hx⟩:N)=b.action g (e x) := by
    obtain ⟨l,h,ha,hb⟩ := hMark g
    rw [hb]
    have hSub : (⟨a.action g x.val,hx⟩ : U)=⟨a₀ l h x.val,hU l h x⟩ :=
      Subtype.ext (congrFun ha x.val)
    exact (congrArg (fun t:U↦(e t:N)) hSub).trans (hE l h x (hU l h x))
  have he (g : G)(x : U) :
      f (actualInvariantOpenOrbit a U hU' x g)=b.action g (f x) :=
    hE' g x (hU' g x)
  have hM := actualInvariantOpenComparisonMoment_eq a b U hU' f
    (contMDiff_subtype_val.comp e.contMDiff) he Ω Ψ μ ν hμ hν hForm p hBase
  let C : ActualOpenHamiltonianComparison (G:=G) (r∘μ) (r∘ν) Ω.form Ψ.form :=
    { source := U
      target := W
      chart := e
      moment := fun x↦congrArg r (hM x)
      form := hForm
      equivariant := fun g x hx hxg↦hE' g ⟨x,hx⟩ hxg }
  exact exists_actualLocalMomentOrbitGerm_of_invariantComparison (r∘μ) (r∘ν) Ω.form Ψ.form C
    hU' p (r (μ p.val)) rfl hFiber

end CannasHarness.Chapter28ActualMarkedEndpointOrbitGerm
