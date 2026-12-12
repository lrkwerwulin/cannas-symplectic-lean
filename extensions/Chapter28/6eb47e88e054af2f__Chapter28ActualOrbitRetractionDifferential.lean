import CannasHarness.Chapter28ActualRadialOrbitTube

/-! Native differential of the actual original-orbit retraction. This
prepares the zero-orbit term in the relative de Rham homotopy formula.
No relative primitive or minimal-coupling model is assumed or proved. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOrbitRetractionDifferential
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

def actualOriginalRetraction (q : TubeQuotient T) : M :=
  (actualTubeHomeomorph T (radialMap T 0 q)).val

/-- Native C∞ into the ORIGINAL manifold, not just a map into an orbit set. -/
theorem actualOriginalRetraction_smooth (R : UniformOrbitProduct T) :
    letI := tubeChartedSpace T
    ContMDiff I I ∞ (actualOriginalRetraction T) := by
  letI := tubeChartedSpace T
  have h0 : ContMDiff I I ∞ (radialMap T 0) :=
    radialMap_smooth T R 0 (fun _ _ ↦ by simpa only [zero_smul] using T.normal_zero)
  exact contMDiff_subtype_val.comp ((actualTubeDiffeomorph T).contMDiff_toFun.comp h0)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Literal actual orbit value on representatives. -/
theorem actualOriginalRetraction_actual (g : G) (v : normalOpen T) :
    actualOriginalRetraction T (tubeProjection T (g,v)) = ψ.action g p :=
  radialMap_zero_original T g v

/-- Full native chain-rule identity. Normal tangent directions disappear
because the actual original retraction is literally independent of v. -/
theorem actualOriginalRetraction_native_derivative (R : UniformOrbitProduct T)
    (z : G × normalOpen T) (a : D × N) :
    letI := tubeChartedSpace T
    mfderiv I I (actualOriginalRetraction T) (tubeProjection T z)
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z a) =
      mfderiv 𝓘(ℝ,D) I (fun g : G ↦ ψ.action g p) z.1 a.1 := by
  letI := tubeChartedSpace T
  let o : G → M := fun g ↦ ψ.action g p
  have ho : ContMDiff 𝓘(ℝ,D) I ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hEq : actualOriginalRetraction T ∘ tubeProjection T = o ∘ Prod.fst :=
    funext (fun x ↦ actualOriginalRetraction_actual T x.1 x.2)
  have hA := mfderiv_comp z ((actualOriginalRetraction_smooth T R).mdifferentiableAt (by simp))
    ((tubeProjection_smooth T).mdifferentiableAt (by simp))
  have hf : MDifferentiableAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,D) Prod.fst z := mdifferentiableAt_fst
  have hB := mfderiv_comp z (ho.mdifferentiableAt (by simp)) hf
  rw [hEq] at hA
  have he := hA.symm.trans hB
  have hp := congrArg (fun B : (D × N) →L[ℝ] E ↦ B a) he
  rw [mfderiv_fst] at hp
  change (mfderiv I I (actualOriginalRetraction T) (tubeProjection T z) : E →L[ℝ] E)
    ((mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z : (D × N) →L[ℝ] E) a) =
    (mfderiv 𝓘(ℝ,D) I o z.1 : D →L[ℝ] E) a.1 at hp
  exact hp

/-- Actual retraction pullback vanishes when the original orbit pairing
is zero. This hypothesis is discharged from native Hamiltonian input in
the next module, not silently assumed to be the desired normal form. -/
theorem actualOriginalRetraction_pullback_pairing_zero (R : UniformOrbitProduct T)
    (omega : M → LinearMap.BilinForm ℝ E)
    (hOrbit : ∀ (g : G) (a b : D), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,D) I (fun k : G ↦ ψ.action k p) g a)
      (mfderiv 𝓘(ℝ,D) I (fun k : G ↦ ψ.action k p) g b) = 0)
    (q : TubeQuotient T) (u v : E) :
    letI := tubeChartedSpace T
    omega (actualOriginalRetraction T q)
      (mfderiv I I (actualOriginalRetraction T) q u)
      (mfderiv I I (actualOriginalRetraction T) q v) = 0 := by
  letI := tubeChartedSpace T
  induction q using Quotient.inductionOn with
  | h x =>
    let z : G × normalOpen T := x
    change omega (actualOriginalRetraction T (tubeProjection T z))
      (mfderiv I I (actualOriginalRetraction T) (tubeProjection T z) u)
      (mfderiv I I (actualOriginalRetraction T) (tubeProjection T z) v) = 0
    let A : (D × N) →L[ℝ] E := mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z
    let B : E →L[ℝ] E := mfderiv I I (actualOriginalRetraction T) (tubeProjection T z)
    have hA : Surjective A := tubeProjection_native_surjective T R z
    obtain ⟨a,ha⟩ := hA u
    obtain ⟨b,hb⟩ := hA v
    have hda : B (A a) = mfderiv 𝓘(ℝ,D) I (fun g : G ↦ ψ.action g p) z.1 a.1 :=
      actualOriginalRetraction_native_derivative T R z a
    have hdb : B (A b) = mfderiv 𝓘(ℝ,D) I (fun g : G ↦ ψ.action g p) z.1 b.1 :=
      actualOriginalRetraction_native_derivative T R z b
    have hr : actualOriginalRetraction T (tubeProjection T z) = ψ.action z.1 p :=
      actualOriginalRetraction_actual T z.1 z.2
    change omega (actualOriginalRetraction T (tubeProjection T z)) (B u) (B v) = 0
    rw [← ha,← hb,hda,hdb,hr]
    exact hOrbit z.1 a.1 b.1

end CannasHarness.Chapter28ActualOrbitRetractionDifferential
