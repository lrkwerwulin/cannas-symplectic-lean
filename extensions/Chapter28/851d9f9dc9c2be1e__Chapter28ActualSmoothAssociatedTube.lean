import CannasHarness.Chapter28ActualQuotientLocalSections
import CannasHarness.Chapter28SmoothSectionSplitDerivative

/-! Actual smooth associated orbit tube: native atlas and diffeomorphism,
smooth actual G-action, genuine local quotient sections through every
representative, and split-surjective native quotient differential.
No symplectic orbit normal form or Delzant classification is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualQuotientLocalSections
open CannasHarness.Chapter28SmoothSectionSplitDerivative
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

/-- Actual global quotient action, not a freely chosen action on a new model. -/
def quotientAction (a : G) (q : TubeQuotient T) : TubeQuotient T :=
  (actualTubeHomeomorph T).symm ⟨ψ.action a (actualTubeHomeomorph T q).val,
    T.neighborhood_invariant a _ (actualTubeHomeomorph T q).property⟩

/-- The actual induced map intertwines the original action at every point. -/
theorem quotientAction_identification (a : G) (q : TubeQuotient T) :
    (actualTubeHomeomorph T (quotientAction T a q)).val = ψ.action a (actualTubeHomeomorph T q).val :=
  congrArg Subtype.val ((actualTubeHomeomorph T).apply_symm_apply _)

/-- On actual representatives this IS the native left G action. -/
theorem quotientAction_representative (a g : G) (v : normalOpen T) :
    quotientAction T a (tubeProjection T (g,v)) = tubeProjection T (a*g,v) := by
  apply (actualTubeHomeomorph T).injective
  apply Subtype.ext
  exact (quotientAction_identification T a _).trans (T.identification_equivariant a g v).symm

/-- Native identity law of the induced original action. -/
theorem quotientAction_one (q : TubeQuotient T) : quotientAction T 1 q = q := by
  apply (actualTubeHomeomorph T).injective
  apply Subtype.ext
  rw [quotientAction_identification,ψ.one]

/-- Native composition law of the induced original action. -/
theorem quotientAction_mul (a b : G) (q : TubeQuotient T) :
    quotientAction T (a*b) q = quotientAction T a (quotientAction T b q) := by
  apply (actualTubeHomeomorph T).injective
  apply Subtype.ext
  rw [quotientAction_identification,quotientAction_identification,quotientAction_identification,ψ.mul]

/-- The actual induced G action, with literal native laws proved above. -/
@[implicit_reducible]
def quotientMulAction : MulAction G (TubeQuotient T) where
  smul := quotientAction T
  one_smul := quotientAction_one T
  mul_smul := quotientAction_mul T

/-- Actual smooth action in both G and quotient variables. -/
theorem quotientAction_smooth :
    letI := tubeChartedSpace T
    ContMDiff ((𝓘(ℝ,D)).prod I) I ∞ (fun z : G × TubeQuotient T ↦ quotientAction T z.1 z.2) := by
  letI := tubeChartedSpace T
  have hJ : ContMDiff I I ∞ (fun q : TubeQuotient T ↦ (actualTubeHomeomorph T q).val) :=
    contMDiff_subtype_val.comp (actualTubeDiffeomorph T).contMDiff_toFun
  have hF : ContMDiff ((𝓘(ℝ,D)).prod I) I ∞
      (fun z : G × TubeQuotient T ↦ ψ.action z.1 (actualTubeHomeomorph T z.2).val) :=
    ψ.smooth.comp (contMDiff_fst.prodMk (hJ.comp contMDiff_snd))
  have hU : ContMDiff ((𝓘(ℝ,D)).prod I) I ∞
      (fun z : G × TubeQuotient T ↦ (⟨ψ.action z.1 (actualTubeHomeomorph T z.2).val,
        T.neighborhood_invariant z.1 _ (actualTubeHomeomorph T z.2).property⟩ : tubeOpen T)) :=
    (ContMDiff.subtypeVal_comp_iff (tubeOpen T) _).mp hF
  exact (actualTubeDiffeomorph T).contMDiff_invFun.comp hU

/-- Native right inverse of dπ at EVERY original representative. -/
theorem tubeProjection_native_split [LieGroup 𝓘(ℝ,D) ∞ G] (R : UniformOrbitProduct T) (z : G × normalOpen T) :
    letI := tubeChartedSpace T
    ∃ A : E →L[ℝ] (D × N),
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z : (D × N) →L[ℝ] E).comp A =
        ContinuousLinearMap.id ℝ E := by
  letI := tubeChartedSpace T
  obtain ⟨s,hs,hz,hr⟩ := quotientProjection_has_right_section_germ R z
  have hπ : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I ∞ (tubeProjection T) := tubeProjection_smooth T
  exact split_mfderiv_of_smooth_right_section_germ (tubeProjection T) z s hπ hs hz hr

/-- Genuine native dπ surjectivity, deduced from the actual constructed section. -/
theorem tubeProjection_native_surjective [LieGroup 𝓘(ℝ,D) ∞ G] (R : UniformOrbitProduct T) (z : G × normalOpen T) :
    letI := tubeChartedSpace T
    Surjective (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z : (D × N) →L[ℝ] E) := by
  letI := tubeChartedSpace T
  obtain ⟨A,hA⟩ := tubeProjection_native_split T R z
  intro w
  exact ⟨A w,congrArg (fun B : E →L[ℝ] E ↦ B w) hA⟩

section RawHamiltonian
variable {D₀ E₀ G₀ : Type}
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace D₀ G₀]
  [LieGroup 𝓘(ℝ,D₀) ∞ G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [IsMulCommutative G₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀] [T2Space M₀]
local notation "I₀" => 𝓘(ℝ,E₀)

/-- RAW original Hamiltonian pointwise identities construct the actual
normal complement, invariant slice, small native-H associated tube and
uniform smooth local products. The atlas/diffeomorphism are explicit;
π is native C∞ and its native differential is split-surjective everywhere.
No H smooth atlas, quotient normal form, product inverse or submersion
witness is assumed. This does NOT assert symplectic pullback normal form. -/
theorem exists_raw_hamiltonian_smooth_orbit_tube
    (ψ₀ : SmoothAction D₀ G₀ E₀ M₀) (p₀ : M₀)
    (omega : M₀ → LinearMap.BilinForm ℝ E₀)
    (ha : (omega p₀).IsAlt) (hn : (omega p₀).Nondegenerate)
    (homega : ∀ (g : G₀) (v w : E₀), omega (ψ₀.action g p₀)
      (mfderiv I₀ I₀ (ψ₀.action g) p₀ v) (mfderiv I₀ I₀ (ψ₀.action g) p₀ w) = omega p₀ v w)
    (Hμ : D₀ → M₀ → ℝ) (hdμ : ∀ a, MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (Hμ a) p₀)
    (hinv : ∀ a (g : G₀), Hμ a (ψ₀.action g p₀) = Hμ a p₀)
    (hHam : ∀ (a : D₀) (v : E₀), omega p₀ (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1 a) v =
      mfderiv I₀ 𝓘(ℝ,ℝ) (Hμ a) p₀ v) :
    let L := (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1).range
    ∃ (N : Submodule ℝ E₀) (C : ActualStabilizerTransverseChart ψ₀ p₀ L N)
      (T : ActualTopologicalAssociatedTube ψ₀ p₀ C) (_R : UniformOrbitProduct T),
      letI := tubeChartedSpace T
      IsManifold I₀ ∞ (TubeQuotient T) ∧
      ContMDiff ((𝓘(ℝ,D₀)).prod 𝓘(ℝ,N)) I₀ ∞ (tubeProjection T) ∧
      ∀ z : G₀ × normalOpen T,
        ∃ A : E₀ →L[ℝ] (D₀ × N),
          (mfderiv ((𝓘(ℝ,D₀)).prod 𝓘(ℝ,N)) I₀ (tubeProjection T) z : (D₀ × N) →L[ℝ] E₀).comp A =
            ContinuousLinearMap.id ℝ E₀ := by
  obtain ⟨N,C,⟨T0⟩⟩ := exists_raw_hamiltonian_topological_orbit_tube ψ₀ p₀ omega ha hn homega Hμ hdμ hinv hHam
  obtain ⟨T,_,_,⟨R⟩⟩ := exists_actual_uniform_associated_subtube ψ₀ p₀ C T0 rfl
  exact ⟨N,C,T,R,tube_isManifold T,tubeProjection_smooth T,tubeProjection_native_split T R⟩

end RawHamiltonian

end CannasHarness.Chapter28ActualSmoothAssociatedTube
