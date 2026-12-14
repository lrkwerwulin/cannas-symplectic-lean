import CannasHarness.Chapter24ActualBasicTwoTensorLinear

/-! Compare original two-tensor values for different true tangent
lifts and representatives on the exact first orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitBasicComparisons

open Ch24ActualFirstOrbitProjectionSmooth Ch24ActualFirstOrbitProjectionSurjective
open Ch24ActualFirstOrbitVerticalKernel Ch24ActualOrbitPatchProjection Ch24ActualBasicTwoTensorLinear

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualOrbitProjectionCoordinates Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))
  (hN : IsClosed (N : Set G))

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "c" => actualFirstOrbitCommonChart ψ w μ hm N hi hN
local notation "AP" => actualFirstOrbitAtlasPatch ψ w μ hm N hi hN
local notation "Euc" => actualFirstOrbitEuclideanEquiv ψ w μ hm N hi
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN

local notation "IC" => 𝓘(ℝ,C)
local notation "Ω" => actualFirstLevelForm ψ w μ hm N hi

/-- The genuine differential in the previously fixed two atlases. -/
def actualFirstOrbitDifferential (p : L) : K →L[ℝ] F :=
  letI := A
  letI := AQ
  mfderiv IK IF π₀ p

local notation "dp" => actualFirstOrbitDifferential ψ w μ hm N hi hN

theorem actual_firstOrbit_fixedAction_preserves_projection (n : N) :
    letI := A
    π₀ ∘ (aN).action n = π₀ := by
  letI := A
  funext p
  exact (nativeActionOrbitProjection_eq_iff aN ((aN).action n p) p).mpr ⟨n,rfl⟩

theorem actual_firstOrbit_fixedAction_tangent (n : N) (p : L) :
    letI := A
    (dp ((aN).action n p)).comp (mfderiv IK IK ((aN).action n) p) = dp p := by
  letI := A
  letI := AQ
  let g := (aN).action n
  have hg : ContMDiff IK IK ∞ g := (aN).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hπ := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have h := mfderiv_comp (I := IK) (I' := IK) (I'' := IF) p
    (hπ.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hh : π₀ ∘ g = π₀ := actual_firstOrbit_fixedAction_preserves_projection ψ w μ hm N hi n
  rw [hh] at h
  exact h.symm

theorem actual_firstOrbit_fixedAction_twoTensor (hψ : ψ.IsSymplectic w)
    (n : N) (p : L) (u v : K) :
    letI := A
    let dg : K →L[ℝ] K := mfderiv IK IK ((aN).action n) p
    Ω ((aN).action n p) ![dg u,dg v] = Ω p ![u,v] := by
  letI := A
  let g := (aN).action n
  let dg : K →L[ℝ] K := mfderiv IK IK g p
  have h := actual_firstLevel_form_subgroup_invariant ψ w μ hm N hi hψ n
  have hh := congrArg (fun η : Form K L 2 ↦ η p ![u,v]) h
  change Ω (g p) (fun i ↦ dg (![u,v] i)) = Ω p ![u,v] at hh
  have hvec : (fun i ↦ dg (![u,v] i)) = ![dg u,dg v] := by
    funext i
    fin_cases i <;> rfl
  rwa [hvec] at hh

/-- Every representative and every actual tangent lift give the
same value. The fixed transporter does not have to vary smoothly. -/
theorem actual_firstOrbit_originalTwoTensor_lifts_eq (hψ : ψ.IsSymplectic w)
    (p r : L) (hp : π₀ p = π₀ r) (u v u' v' : K)
    (hu : dp p u = dp r u') (hv : dp p v = dp r v') :
    letI := A
    Ω p ![u,v] = Ω r ![u',v'] := by
  letI := A
  obtain ⟨n,hn⟩ := (nativeActionOrbitProjection_eq_iff aN r p).mp hp.symm
  let g := (aN).action n
  let dg : K →L[ℝ] K := mfderiv IK IK g p
  have hgp : g p = r := hn
  have hcomp : (dp (g p)).comp dg = dp p :=
    actual_firstOrbit_fixedAction_tangent ψ w μ hm N hi hN n p
  rw [hgp] at hcomp
  have htu : dp r (dg u) = dp r u' := (DFunLike.congr_fun hcomp u).trans hu
  have htv : dp r (dg v) = dp r v' := (DFunLike.congr_fun hcomp v).trans hv
  have hrad : {z : K | ∀ t : K, Ω r ![z,t] = 0} = (dp r).ker :=
    actual_firstOrbitProjection_actual_form_radical ψ w μ hm N hi hN r
  have hDiff (x y : K) (hxy : dp r x = dp r y) : ∀ t : K, Ω r ![x-y,t] = 0 := by
    have hk : x-y ∈ (dp r).ker := by
      change dp r (x-y) = 0
      rw [map_sub,hxy,sub_self]
    have hz : x-y ∈ {z : K | ∀ t : K, Ω r ![z,t] = 0} := hrad.symm ▸ hk
    exact hz
  have hInv : Ω (g p) ![dg u,dg v] = Ω p ![u,v] :=
    actual_firstOrbit_fixedAction_twoTensor ψ w μ hm N hi hψ n p u v
  rw [hgp] at hInv
  exact hInv.symm.trans
    (native_twoTensor_eq_of_radicalDifferences (Ω r) (dg u) u' (dg v) v'
      (hDiff (dg u) u' htu) (hDiff (dg v) v' htv))

#print axioms actual_firstOrbit_fixedAction_preserves_projection
#print axioms actual_firstOrbit_fixedAction_tangent
#print axioms actual_firstOrbit_fixedAction_twoTensor
#print axioms actual_firstOrbit_originalTwoTensor_lifts_eq
end CannasHarness.Smooth.Ch24ActualFirstOrbitBasicComparisons
