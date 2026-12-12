import CannasHarness.Chapter28OrbitInvariantRelativePrimitive

/-! Actual invariant affine pencil and a TRUE invariant spatial window
uniform on [-1,2], constructed from the whole original zero-orbit match,
compact actual orbit and the checked shared open native pencil locus.
No nondegenerate path or time-extension witness is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OrbitMoserInvariantPencil
open CannasHarness.Smooth
open CannasHarness.NativeInvariantNeighborhood
open CannasHarness.Smooth.Ch16BanyagaPencil
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Smooth.Ch07NativePencilOpen
open CannasHarness.Smooth.Ch07RelativeMoserNeighborhood
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive

section CompactOrbit
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N} (T : ActualTopologicalAssociatedTube ψ p C)
local instance quotientCharts : ChartedSpace E (TubeQuotient T) := tubeChartedSpace T

/-- The ORIGINAL zero orbit is compact, from actual compact G and the
true native representative projection, not an assumed orbit manifold. -/
theorem actualZeroOrbit_compact : IsCompact (zeroOrbit T) := by
  have hPair : ContMDiff 𝓘(ℝ,D) ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞
      (fun g : G ↦ (g,(⟨0,T.normal_zero⟩ : normalOpen T))) := contMDiff_id.prodMk contMDiff_const
  exact isCompact_range (((tubeProjection_smooth T).comp hPair).continuous)

omit [CompactSpace G] in
/-- Every original G map preserves the ACTUAL zero orbit. -/
theorem actualZeroOrbit_invariant (a : G) (q : TubeQuotient T) (hq : q ∈ zeroOrbit T) :
    quotientAction T a q ∈ zeroOrbit T := by
  obtain ⟨g,rfl⟩ := hq
  exact ⟨a*g,(quotientAction_representative T a g ⟨0,T.normal_zero⟩).symm⟩
end CompactOrbit

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local instance actualQuotientCharts : ChartedSpace E (TubeQuotient P.tube) := tubeChartedSpace P.tube
local instance actualQuotientManifold : IsManifold IE ∞ (TubeQuotient P.tube) := tube_isManifold P.tube

include hPres in
/-- The literal affine pencil of the two GENUINELY CONSTRUCTED forms
is invariant under actual original G on ALL real times. -/
theorem orbitPencil_invariant (t : ℝ) :
    ActualActionInvariantTwo P (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) := by
  intro a q u v
  change (1-t)*(orbitModelForm eta hPres S C P).form (quotientAction P.tube a q)
      ![nativeActionDifferential P.tube a q u,nativeActionDifferential P.tube a q v] +
    t*(orbitOriginalForm eta S C P).form (quotientAction P.tube a q)
      ![nativeActionDifferential P.tube a q u,nativeActionDifferential P.tube a q v] =
    (1-t)*(orbitModelForm eta hPres S C P).form q ![u,v] + t*(orbitOriginalForm eta S C P).form q ![u,v]
  exact congrArg₂ (fun x y : ℝ ↦ (1-t)*x+t*y)
    (orbitModelForm_invariant eta hPres S C P a q u v)
    (orbitOriginalForm_invariant eta hPres S C P a q u v)

include hPres in
/-- Actual compact-orbit/compact-clock shrinking constructs a SINGLE
G-invariant open neighborhood of the WHOLE zero orbit with nondegenerate
pencil at EVERY t in [-1,2]. This gives a real time buffer around [0,1]. -/
theorem exists_actual_invariant_orbit_pencil_window :
    ∃ U : Set (TubeQuotient P.tube), IsOpen U ∧ zeroOrbit P.tube ⊆ U ∧
      (∀ (a : G) (q : TubeQuotient P.tube),quotientAction P.tube a q ∈ U ↔ q ∈ U) ∧
      ∀ t ∈ Icc (-1 : ℝ) 2, ∀ q ∈ U,
        pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q := by
  let w0 := orbitModelForm eta hPres S C P
  let w1 := orbitOriginalForm eta S C P
  have hLocus : IsOpen {z : ℝ×TubeQuotient P.tube | pointNondegenerate (pencil w0 w1 z.1) z.2} :=
    pencil_locus_open w0 w1
  have hZero (q : TubeQuotient P.tube) (hq : q ∈ zeroOrbit P.tube) (t : ℝ) :
      pointNondegenerate (pencil w0 w1 t) q := by
    have hEq := orbitForms_whole_zero eta hPres S C P q hq
    have h := pencil_at_full_agreement w0 w1 q hEq t
    change radicalZero (show E [⋀^Fin 2]→L[ℝ] ℝ from (pencil w0 w1 t) q)
    rw [h]
    exact w0.isSymplectic.2.2 q
  have hProd : Icc (-1 : ℝ) 2 ×ˢ zeroOrbit P.tube ⊆
      {z : ℝ×TubeQuotient P.tube | pointNondegenerate (pencil w0 w1 z.1) z.2} := by
    rintro ⟨t,q⟩ ⟨_,hq⟩
    exact hZero q hq t
  obtain ⟨A,B,_hA,hB,hIA,hZB,hAB⟩ := generalized_tube_lemma isCompact_Icc
    (actualZeroOrbit_compact P.tube) hLocus hProd
  letI : MulAction G (TubeQuotient P.tube) := quotientMulAction P.tube
  have hCont : Continuous (fun z : G×TubeQuotient P.tube ↦ z.1 • z.2) := (quotientAction_smooth P.tube).continuous
  let U := invariantCore (G := G) B
  refine ⟨U,isOpen_invariantCore hCont hB,?_,?_,?_⟩
  · intro q hq a
    exact hZB (actualZeroOrbit_invariant P.tube a q hq)
  · intro a q
    exact smul_mem_invariantCore_iff B a q
  · intro t ht q hq
    have hqB : q ∈ B := invariantCore_subset (G := G) B (show q ∈ invariantCore (G := G) B from hq)
    exact hAB (show (t,q) ∈ A ×ˢ B from ⟨hIA ht,hqB⟩)

end CannasHarness.Chapter28OrbitMoserInvariantPencil
