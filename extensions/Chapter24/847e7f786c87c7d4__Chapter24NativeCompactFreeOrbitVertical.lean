import CannasHarness.Chapter24NativeCompactFreeOrbitProjection

/-! The actual vertical tangent of the same native compact free orbit
projection is the range of the actual generator differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24NativeCompactFreeOrbitVertical
open Ch24NativeCompactFreeOrbit Ch24NativeCompactFreeOrbitProjection
open Ch24ActualOrbitPatchProjection Ch24ActualOrbitCommonModel Ch24ActualFreeActionSlice

variable {C K H X : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group H] [TopologicalSpace H] [CompactSpace H] [ChartedSpace C H] [LieGroup 𝓘(ℝ,C) ∞ H]
  [TopologicalSpace X] [T2Space X] [ChartedSpace K X] [IsManifold 𝓘(ℝ,K) ∞ X]
  (a : SmoothAction C H K X)
  (hf : ∀ (g : H) (x : X), a.action g x = x → g = 1)

local notation "S" => nativeActionSliceGenerator a
local notation "Q" => NativeActionOrbitQuotient a
local notation "q" => nativeActionOrbitProjection a
local notation "F" => NativeOrbitCommonCoordinates C K
local notation "IC" => 𝓘(ℝ,C)
local notation "IK" => 𝓘(ℝ,K)
local notation "IF" => 𝓘(ℝ,F)
local notation "AQ" => nativeCompactFreeOrbitChartedSpace a hf

omit [FiniteDimensional ℝ C] [FiniteDimensional ℝ K] [LieGroup IC ∞ H]
  [CompactSpace H] [T2Space X] [IsManifold IK ∞ X] in
theorem native_compactFreeOrbitProjection_constant_onOrbit (p : X) :
    q ∘ (fun g : H ↦ a.action g p) = fun _ : H ↦ q p := by
  funext g
  exact (nativeActionOrbitProjection_eq_iff a (a.action g p) p).mpr ⟨g,rfl⟩

theorem native_compactFreeOrbitProjection_mfderiv_comp_generator (p : X) :
    letI := AQ
    ((mfderiv IK IF q p : K →L[ℝ] F).comp (S p)) = 0 := by
  letI := AQ
  let orbit : H → X := fun g ↦ a.action g p
  have horbit : ContMDiff IC IK ∞ orbit := a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hOne : orbit 1 = p := a.one p
  have hq := native_compactFreeOrbitProjection_smooth a hf
  have hd := mfderiv_comp (I := IC) (I' := IK) (I'' := IF) (1 : H)
    (hq.mdifferentiableAt (by simp)) (horbit.mdifferentiableAt (by simp))
  have hconst : q ∘ orbit = fun _ : H ↦ q p :=
    native_compactFreeOrbitProjection_constant_onOrbit a p
  rw [hconst,mfderiv_const,hOne] at hd
  exact hd.symm

/-- The actual dπ kills the actual infinitesimal orbit. The fiber
dimension from the genuine complement and the verified submersion
identity proves that this is the entire actual kernel. -/
theorem native_compactFreeOrbitProjection_mfderiv_ker (p : X) :
    letI := AQ
    (mfderiv IK IF q p : K →L[ℝ] F).ker = (S p).range := by
  letI := AQ
  let D : K →L[ℝ] F := mfderiv IK IF q p
  let gen : C →L[ℝ] K := S p
  have hc : D.comp gen = 0 := native_compactFreeOrbitProjection_mfderiv_comp_generator a hf p
  have hle : gen.range ≤ D.ker := by
    rintro _ ⟨v,rfl⟩
    exact DFunLike.congr_fun hc v
  have hGen : Injective gen := native_compactFreeOrbit_generator_injective a hf p
  have hK : Module.finrank ℝ C ≤ Module.finrank ℝ K :=
    LinearMap.finrank_le_finrank_of_injective (f := gen.toLinearMap) hGen
  have hGenRank : Module.finrank ℝ gen.range = Module.finrank ℝ C :=
    (LinearEquiv.ofInjective gen.toLinearMap hGen).finrank_eq.symm
  have hRank := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (native_compactFreeOrbitProjection_mfderiv_surjective a hf p),
    finrank_top] at hRank
  have hF : Module.finrank ℝ F = Module.finrank ℝ K - Module.finrank ℝ C :=
    finrank_euclideanSpace_fin
  have hn : Module.finrank ℝ D.ker = Module.finrank ℝ C := by omega
  exact (Submodule.eq_of_le_of_finrank_le hle (hn.trans hGenRank.symm).le).symm

#print axioms native_compactFreeOrbitProjection_constant_onOrbit
#print axioms native_compactFreeOrbitProjection_mfderiv_comp_generator
#print axioms native_compactFreeOrbitProjection_mfderiv_ker
end CannasHarness.Smooth.Ch24NativeCompactFreeOrbitVertical

