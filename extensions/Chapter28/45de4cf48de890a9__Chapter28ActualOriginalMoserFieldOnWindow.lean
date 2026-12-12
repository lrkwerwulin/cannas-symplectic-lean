import CannasHarness.Chapter28ActualNativeMoserFieldSymmetry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualOriginalMoserFieldOnWindow
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualHamiltonianComparisonInvariant
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeComparisonInvariantPencil
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualNativeMoserFieldChart
open CannasHarness.Chapter28ActualNativeMoserFieldSymmetry

variable {G D E F M N:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)
local notation "I" => Icc (0:ℝ) 1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- The true time derivative of the original affine pencil has
the actual signed target-minus-source direction. -/
theorem actualNativeComparisonPencil_hasDerivAt_time
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2) (p:M) (t:ℝ) :
    let d : A₂ := (Form.pullback (E:=E) (C:M→N) B p)-(A p)
    HasDerivAt (fun s:ℝ↦(show A₂ from actualNativeComparisonAffinePencil C A B s p)) d t := by
  let d : A₂ := (Form.pullback (E:=E) (C:M→N) B p)-(A p)
  let a : A₂ := A p
  change HasDerivAt (fun s:ℝ↦a+s • d) d t
  simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const d).const_add a

/-- Build the actual original signed equivariant Moser field
on a genuine open spacetime domain containing a common
full-unit-time window around the given whole matching center.
The actual original partial comparison and primitive are input
and kept unchanged. This theorem does not supply a flow. -/
theorem exists_actualOriginalMoserInverseFieldOnWindow
    (ψ₀:SmoothAction D G E M) (η₀:SymplecticForm E M) (μ₀:M→D→L[ℝ]ℝ)
    (hs₀:ψ₀.IsSymplectic η₀) (hm₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction D G F N) (η₁:SymplecticForm F N) (μ₁:N→D→L[ℝ]ℝ)
    (hs₁:ψ₁.IsSymplectic η₁) (hm₁:IsMomentMap ψ₁ η₁ μ₁)
    (C:PartialDiffeomorph I₀ I₁ M N ∞)
    (hC:∀g:G,∀p∈C.source,ψ₀.action g p∈C.source ∧ C (ψ₀.action g p)=ψ₁.action g (C p))
    (hM:∀p∈C.source,μ₁ (C p)=μ₀ p)
    (O Z:Set M) (hO:IsOpen O) (hZO:Z⊆O) (hOC:O⊆C.source)
    (hZ:∀p∈Z,Form.pullback (C:M→N) η₁.form p=η₀.form p)
    (hAct:∀g:G,∀p∈O,ψ₀.action g p∈O)
    (a:Form E M 1)
    (hSm:∀p:M,ContDiffOn ℝ ∞ (Form.inChart a p) ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' O))
    (hd:∀p∈O,Form.exteriorDerivative a p=(Form.pullback (E:=E) (C:M→N) η₁.form p)-(η₀.form p))
    (hA0:∀p∈Z,a p=0)
    (hAI:∀g:G,∀p∈O,Form.pullback (ψ₀.action g) a p=a p)
    (hAH:∀p∈O,∀v:D,Form.eval₁ a p (ψ₀.fundamental v p)=0) :
    ∃W:Set M,
      let P := actualNativeComparisonAffinePencil C η₀.form η₁.form
      let Ω := actualNativeComparisonPencilOpenLocus C η₀.form η₁.form ∩ Prod.snd ⁻¹' O
      let X := actualNativeMoserInverseField P a
      IsOpen W ∧ Z⊆W ∧ W⊆O ∧ (∀g:G,∀p∈W,ψ₀.action g p∈W) ∧
      IsOpen Ω ∧ I×ˢW⊆Ω ∧ (∀p∈Z,∀t:ℝ,X t p=0) ∧
      (∀z∈Ω,∀v:E,Form.eval₂ (P z.1) z.2 (X z.1 z.2) v= -Form.eval₁ a z.2 v) ∧
      (∀z∈Ω,∀g:G,(z.1,ψ₀.action g z.2)∈Ω ∧
        X z.1 (ψ₀.action g z.2)=(mfderiv I₀ I₀ (ψ₀.action g) z.2:E→L[ℝ]E) (X z.1 z.2)) ∧
      (∀z∈Ω,∀v:D,(mfderiv I₀ 𝓘(ℝ,ℝ) (fun p:M↦μ₀ p v) z.2:E→L[ℝ]ℝ) (X z.1 z.2)=0) ∧
      (∀z∈Ω,Form.exteriorDerivative (P z.1) z.2=0 ∧
        HasDerivAt (fun t:ℝ↦(show A₂ from P t z.2)) (Form.exteriorDerivative a z.2) z.1) ∧
      ∀p:M,ContDiffOn ℝ ∞ (actualNativeMoserFieldChartValue P a p)
        {z:ℝ×E|z.2∈(chartAt E p).target ∧ (z.1,(chartAt E p).symm z.2)∈Ω} := by
  obtain ⟨U,hU,hZU,hUC,hUI,hUP⟩ := exists_actualNativeInvariantComparisonPencilWindow
    ψ₀ η₀ hs₀ ψ₁ η₁ hs₁ C hC Z (fun p hp↦⟨hOC (hZO hp),hZ p hp⟩)
  let P := actualNativeComparisonAffinePencil C η₀.form η₁.form
  let Ω := actualNativeComparisonPencilOpenLocus C η₀.form η₁.form ∩ Prod.snd ⁻¹' O
  let X := actualNativeMoserInverseField P a
  let W := U∩O
  have hΩ : IsOpen Ω := (actualNativeComparisonPencilOpenLocus_open C η₀.form η₁.form
    η₀.isSymplectic.1 η₁.isSymplectic.1).inter (hO.preimage continuous_snd)
  have hWO (z:ℝ×M) (hz:z∈I×ˢW) : z∈Ω :=
    ⟨⟨hUC hz.2.1,(hUP z.2 hz.2.1 z.1 hz.1).1⟩,hz.2.2⟩
  refine ⟨W,hU.inter hO,fun p hp↦⟨hZU hp,hZO hp⟩,inter_subset_right,
    fun g p hp↦⟨hUI g p hp.1,hAct g p hp.2⟩,hΩ,hWO,
    fun p hp t↦actualNativeMoserInverseField_zero P a t p (hA0 p hp),
    fun z hz v↦actualNativeMoserInverseField_contraction_eval P a z.1 z.2 hz.1.2 v,?_,?_,?_,?_⟩
  · intro z hz g
    let f : Diffeomorph I₀ I₀ M M ∞ := actualNativeSmoothActionElementDiffeomorphism ψ₀ g
    let D₀ : E≃L[ℝ]E := f.mfderivToContinuousLinearEquiv (by simp : (∞:ℕ∞ω)≠0) z.2
    have hPres (u v:E) : Form.eval₂ (P z.1) (f z.2) (D₀ u) (D₀ v)=Form.eval₂ (P z.1) z.2 u v :=
      actualNativeComparisonAffinePencil_preserved ψ₀ η₀ hs₀ ψ₁ η₁ hs₁ C hC z.1 g z.2 hz.1.1 u v
    have hNd : actualNativeComparisonPointRadicalZero (P z.1) (f z.2) := by
      intro u hzero
      obtain ⟨v,hv⟩ := D₀.surjective u
      have hz' : v=0 := hz.1.2 v (fun w↦(hPres v w).symm.trans
        ((congrArg (fun u:E↦Form.eval₂ (P z.1) (f z.2) u (D₀ w)) hv).trans (hzero (D₀ w))))
      rw [←hv,hz',map_zero]
    exact ⟨⟨⟨(hC g z.2 hz.1.1).1,hNd⟩,hAct g z.2 hz.2⟩,
      actualNativeMoserInverseField_equivariant P a z.1 z.2 f hz.1.2 hNd hPres (hAI g z.2 hz.2)⟩
  · intro z hz v
    exact actualOriginalMoserInverseField_moment_tangent C ψ₀ η₀ η₁.form μ₀ hm₀ a z.1 z.2 v hz.1.2
      (actualHamiltonianComparisonDifference_horizontal ψ₀ η₀ μ₀ hm₀ ψ₁ η₁ μ₁ hm₁ C
        (fun g p hp↦(hC g p hp).2) hM z.2 hz.1.1 v) (hAH z.2 hz.2 v)
  · intro z hz
    refine ⟨actualNativeComparisonAffinePencil_closed_at C η₀ η₁ z.2 hz.1.1 z.1,?_⟩
    rw [hd z.2 hz.2]
    exact actualNativeComparisonPencil_hasDerivAt_time C η₀.form η₁.form z.2 z.1
  · intro p
    exact (actualOriginalComparisonMoserChart_contDiffOn C η₀.form η₁.form η₀.isSymplectic.1
      η₁.isSymplectic.1 a O hSm p).mono (fun _ hz↦⟨hz.1,hz.2.1,hz.2.2⟩)

end CannasHarness.Chapter28ActualOriginalMoserFieldOnWindow
