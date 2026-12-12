import CannasHarness.Chapter28ActualFlatRelativePrimitive

/-! Exact original two-form, not a canonical slice model, on the actual
associated tube. Native original Hamiltonian identities discharge the
zero retraction term; the actual intrinsic integral has dα=Φ*η. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28OriginalTubeRelativePrimitive
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06LocalFormTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualOrbitRetractionDifferential
open CannasHarness.Chapter28HamiltonianRetractionFormZero
open CannasHarness.Chapter28FlatActualOrbitHomotopy
open CannasHarness.Chapter28ActualFlatRelativePrimitive

section NativeHeterogeneousPullback
variable {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace Z] [ChartedSpace E Z]
local notation "I" => 𝓘(ℝ,E)
variable {k : ℕ}

/-- Native heterogeneous pullback composition: Q→Q→original M, with
unchanged tangent models and actual different underlying manifolds. -/
theorem native_heterogeneous_pullback_comp (w : Form E Z k) (f : X → Y) (g : Y → Z)
    (hf : MDifferentiable I I f) (hg : MDifferentiable I I g) :
    Form.pullback (E := E) f (Form.pullback (E := E) g w) = Form.pullback (E := E) (g ∘ f) w := by
  funext x
  unfold Form.pullback
  rw [mfderiv_comp x (hg (f x)) (hf x)]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]

/-- Native smooth tensor pullback for distinct source/target manifolds,
by the pinned local-coordinate supplier, not tensor coefficient assumptions. -/
theorem native_heterogeneous_pullback_smooth (f : X → Y) (hf : ContMDiff I I ∞ f)
    (w : Form E Y k) (hw : Form.IsSmoothOn w univ) :
    Form.IsSmoothOn (Form.pullback (E := E) f w) univ := by
  intro x
  let c := chartAt E x
  have hc : ContMDiffOn I I ∞ (f ∘ c.symm) c.target :=
    hf.comp_contMDiffOn contMDiffOn_chart_symm
  have hs := model_pullback_smoothOn (f ∘ c.symm) c.open_target hc w isOpen_univ hw
    (fun _ _ ↦ mem_univ _)
  have he : EqOn (Form.inChart (Form.pullback (E := E) f w) x)
      (Form.pullback (E := E) (f ∘ c.symm) w) c.target := by
    intro y hy
    unfold Form.inChart Form.pullback
    rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
      (by
        have hci : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
        exact ((hci y hy).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp))]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  simpa only [preimage_univ,inter_univ] using hs.congr he
end NativeHeterogeneousPullback

section ActualOriginalForm
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (P : ActualRadialOrbitTube ψ p C)

/-- The actual already-constructed associated-tube equivalence followed
by its original open-submanifold inclusion. -/
def actualTubeOriginalMap (q : TubeQuotient P.tube) : M := (actualTubeHomeomorph P.tube q).val

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actualTubeOriginalMap_smooth :
    letI := tubeChartedSpace P.tube
    ContMDiff I I ∞ (actualTubeOriginalMap P) := by
  letI := tubeChartedSpace P.tube
  exact contMDiff_subtype_val.comp (actualTubeDiffeomorph P.tube).contMDiff_toFun

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The ORIGINAL symplectic two-form pulled back by the actual tube map.
It is not the as-yet-unconstructed canonical minimal-coupling form. -/
def actualTubeOriginalForm (eta : SymplecticForm E M) : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ := by
  letI := tubeChartedSpace P.tube
  exact Form.pullback (E := E) (actualTubeOriginalMap P) eta.form

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actualTubeOriginalForm_smooth (eta : SymplecticForm E M) :
    letI := tubeChartedSpace P.tube
    Form.IsSmoothOn (actualTubeOriginalForm P eta) univ := by
  letI := tubeChartedSpace P.tube
  haveI := tube_isManifold P.tube
  apply native_heterogeneous_pullback_smooth (actualTubeOriginalMap P) (actualTubeOriginalMap_smooth P)
  intro x
  simpa only [preimage_univ,inter_univ] using eta.isSymplectic.1 x

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actualTubeOriginalForm_closed (eta : SymplecticForm E M) (q : TubeQuotient P.tube) :
    letI := tubeChartedSpace P.tube
    Form.exteriorDerivative (actualTubeOriginalForm P eta) q = 0 := by
  letI := tubeChartedSpace P.tube
  haveI := tube_isManifold P.tube
  have hη : Form.IsSmoothOn eta.form univ := by
    intro x
    simpa only [preimage_univ,inter_univ] using eta.isSymplectic.1 x
  have he := exterior_pullback_local (actualTubeOriginalMap P) isOpen_univ
    (actualTubeOriginalMap_smooth P).contMDiffOn eta.form isOpen_univ hη
    (fun _ _ ↦ mem_univ _) q (mem_univ q)
  have h0 (x : M) : eta.form.exteriorDerivative x = 0 := by
    dsimp only [Form.exteriorDerivative]
    rw [eta.isSymplectic.2.1 x (chartAt E x x) ((chartAt E x).map_source (mem_chart_source E x))]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  change Form.exteriorDerivative (Form.pullback (E := E) (actualTubeOriginalMap P) eta.form) q = 0
  rw [he,h0]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

/-- Actual zero retraction pullback is DERIVED from the original native
Hamiltonian identities and true orbit isotropy, not assumed. -/
theorem actualTubeOriginalForm_zero_retraction (eta : SymplecticForm E M)
    (homega : ∀ (g : G) (u v : E), Form.eval₂ eta.form (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = Form.eval₂ eta.form p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt I 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), Form.eval₂ eta.form p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v) :
    letI := tubeChartedSpace P.tube
    Form.pullback (E := E) (radialMap P.tube 0) (actualTubeOriginalForm P eta) = 0 := by
  letI := tubeChartedSpace P.tube
  have h0 := radialMap_smooth P.tube P.uniform 0 (fun _ _ ↦ by simpa only [zero_smul] using P.tube.normal_zero)
  change Form.pullback (E := E) (radialMap P.tube 0)
    (Form.pullback (E := E) (actualTubeOriginalMap P) eta.form) = 0
  rw [native_heterogeneous_pullback_comp eta.form (radialMap P.tube 0) (actualTubeOriginalMap P)
    (h0.mdifferentiable (by simp)) ((actualTubeOriginalMap_smooth P).mdifferentiable (by simp))]
  exact actual_symplectic_retraction_pullback_zero P.tube P.uniform eta homega Hμ hdμ hinv hHam

/-- The ACTUAL original symplectic form on the associated tube has an
explicit smooth relative primitive, constructed by the flattened radial
integral. This is not a canonical-model or Moser-equivalence theorem. -/
theorem original_form_actual_relative_primitive (eta : SymplecticForm E M)
    (homega : ∀ (g : G) (u v : E), Form.eval₂ eta.form (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = Form.eval₂ eta.form p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt I 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), Form.eval₂ eta.form p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v) :
    letI := tubeChartedSpace P.tube
    Form.IsSmoothOn (flatOrbitIntegral P (actualTubeOriginalForm P eta)) univ ∧
    (∀ q, Form.exteriorDerivative (flatOrbitIntegral P (actualTubeOriginalForm P eta)) q = actualTubeOriginalForm P eta q) ∧
    (∀ q ∈ CannasHarness.Chapter28ActualFiberContraction.zeroOrbit P.tube,
      flatOrbitIntegral P (actualTubeOriginalForm P eta) q = 0) := by
  letI := tubeChartedSpace P.tube
  refine ⟨flatOrbitIntegral_smoothOn P _ (actualTubeOriginalForm_smooth P eta),?_,?_⟩
  · exact flatOrbitIntegral_exterior P _ (actualTubeOriginalForm_smooth P eta) (actualTubeOriginalForm_closed P eta)
      (actualTubeOriginalForm_zero_retraction P eta homega Hμ hdμ hinv hHam)
  · exact flatOrbitIntegral_zero_on_orbit P _
end ActualOriginalForm
end CannasHarness.Chapter28OriginalTubeRelativePrimitive
