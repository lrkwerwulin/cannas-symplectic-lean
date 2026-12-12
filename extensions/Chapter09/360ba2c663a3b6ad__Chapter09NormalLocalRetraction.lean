import CannasHarness.Chapter09CotangentCoordinateConstructor
import CannasHarness.Chapter09NormalBundleTopology
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalLocalRetraction
open Ch09NormalChartData Ch09NormalChartMetric Ch09NormalLiftCharts Ch09NormalBundleMaps
open Ch09NormalBundleTopology Ch09CotangentCoordinateConstructor Ch09NormalCoordinateSolver Ch13RawTwoFormPairing
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.prod IE IE)

/-- A true local smooth extension of the canonical normal pairing to
the ambient N×TM. Its second base point may vary independently of q. -/
def extension (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (q₀ : N) (z : N × TangentBundle IE M) : CotangentBundle F N :=
  ofChart q₀ z.1 (pair (twoFormFlat (W S w q₀ z.1)) (D S q₀ z.1)
    (((trivializationAt E (TangentSpace IE) (S.inclusion q₀)) z.2).2))

omit [FiniteDimensional ℝ F] in
theorem extension_smoothAt (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (z : N × TangentBundle IE M) (hbase : z.2.proj=S.inclusion z.1) :
    ContMDiffAt IZ IC ∞ (extension S w z.1) z := by
  let e := trivializationAt E (TangentSpace IE) (S.inclusion z.1)
  have hb : z.2.proj∈e.baseSet := by
    rw [hbase]
    simp [e,TangentBundle.trivializationAt_baseSet]
  have he : z.2∈e.source := e.mem_source.mpr hb
  have hP : ContMDiffAt IZ IF ∞ (fun a : N × TangentBundle IE M => a.1) z :=
    contMDiffAt_fst
  have hV : ContMDiffAt IZ IE ∞ (fun a : N × TangentBundle IE M => (e a.2).2) z :=
    ((e.contMDiffAt_iff (IB := IE) (IM := IZ) (n := ∞) he).mp contMDiffAt_snd).2
  have hw := (W_smoothAt_center S w z.1).comp z hP
  have hd := (D_smoothAt_center S z.1).comp z hP
  have hf0 : ContDiff ℝ ∞ (fun a : TwoForm E => twoFormFlat (E := E) a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := TwoForm E)
      (F := E →L[ℝ] StrongDual ℝ E) (n := ∞) (twoFormFlat (E := E))
  have hf := hf0.contMDiff.contMDiffAt.comp z hw
  exact ofChart_contMDiffAt hP ((hf.clm_apply hV).clm_comp hd)

theorem extension_restricts (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (q₀ : N) (n : OrthogonalNormalBundle S g)
    (hq : n.1.1∈patch S q₀) :
    extension S w q₀ n.1=toCotangent S g w hLag n := by
  let q := n.1.1
  let a : StrongDual ℝ F := pair (twoFormFlat (W S w q₀ q)) (D S q₀ q) (vectorCoordinate S g q₀ n)
  let d := chartFrame q₀ q hq.1
  apply congrArg (fun ξ : CotangentFiber F N q => (⟨q,ξ⟩ : CotangentBundle F N))
  ext u
  have h := toCotangent_chart_formula S g w hLag q₀ n hq
  rw [covectorChart_frame S q₀ (toCotangent S g w hLag n) hq] at h
  have hh := congrArg (fun L : StrongDual ℝ F => L (d.symm u)) h
  change (toCotangent S g w hLag n).snd (d (d.symm u))=a (d.symm u) at hh
  rw [d.apply_symm_apply] at hh
  exact hh.symm

/-- The real smooth extension restricts to the canonical pairing on
a genuine neighborhood in the original normal subspace topology. -/
theorem extension_germ (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (n₀ : OrthogonalNormalBundle S g) :
    extension S w n₀.1.1 ∘ (Subtype.val : OrthogonalNormalBundle S g → N × TangentBundle IE M)
      =ᶠ[𝓝 n₀] toCotangent S g w hLag := by
  have hP : ContinuousAt (fun n : OrthogonalNormalBundle S g => n.1.1) n₀ :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hn : ∀ᶠ n : OrthogonalNormalBundle S g in 𝓝 n₀, n.1.1∈patch S n₀.1.1 :=
    hP ((patch_open S n₀.1.1).mem_nhds (patch_center S n₀.1.1))
  filter_upwards [hn] with n hn
  exact extension_restricts S g w hLag n₀.1.1 n hn

#print axioms extension_smoothAt
#print axioms extension_restricts
#print axioms extension_germ
end CannasHarness.Smooth.Ch09NormalLocalRetraction
