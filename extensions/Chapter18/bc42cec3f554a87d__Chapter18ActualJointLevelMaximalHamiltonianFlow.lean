import CannasHarness.Chapter18ActualRegularLevelMaps
import CannasHarness.Chapter18ActualJointLagrangianTangent
import CannasHarness.Chapter06ActualMaximalTimeFlow

/-! Start with the actual original smooth Hamiltonian fields, not a
supplied action or a globally complete ambient field. Their maximal
native ambient curves conserve all original integrals at every time
for which they are defined. Pointwise existence of complete curves
on the common level gives its actual smooth restricted flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000
noncomputable section
open Set Filter Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

structure ActualJointHamiltonianData (n : ℕ) (E M : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] where
  form : SymplecticForm E M
  f : Fin n → M → ℝ
  field : Fin n → SmoothVectorField E M
  hamiltonian : ∀ i, IsHamiltonianVectorField form (f i) (field i)
  involution : ∀ p i j, actualJointPoissonValue form (f i) (f j) p = 0

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
abbrev level (c : Y) := JointLevel (actualJointIntegralMap H.f) c
abbrev stationary (i : Fin n) : ActualTimeField E M := fun _ x => (H.field i).atPoint x

omit [T2Space M] in
theorem stationary_smooth (i : Fin n) : SmoothTimeField (H.stationary i) :=
  (H.field i).smooth.comp contMDiff_fst

omit [T2Space M] in
theorem field_original (i : Fin n) (x : M) :
    (H.field i).atPoint x = actualJointHamiltonianVector H.form (H.f i) x :=
  actualJointHamiltonianVector_unique H.form (H.f i) x _ ((H.hamiltonian i).2 x)

omit [T2Space M] in
theorem differential_num (i j : Fin n) (x : M) :
    mfderiv IM IR (H.f j) x ((H.field i).atPoint x) = 0 := by
  rw [← (H.hamiltonian j).2 x, H.field_original j x, H.field_original i x]
  exact H.involution x j i

abbrev clock (i : Fin n) (t : ℝ) (x : M) : M :=
  actualMaximalTimeEval (H.stationary i) 0 x t
abbrev domain (i : Fin n) (x : M) : Set ℝ :=
  actualMaximalTimeDomain (H.stationary i) 0 x
abbrev domainSet (i : Fin n) : Set (ℝ × M) := {p | p.1 ∈ H.domain i p.2}

theorem clock_open_smooth (i : Fin n) :
    IsOpen (H.domainSet i) ∧
    ContMDiffOn (ModelWithCorners.prod IR IM) IM ∞ (fun z : ℝ × M => H.clock i z.1 z.2) (H.domainSet i) := by
  have h := actualMaximalTimeFlow_open_and_jointly_smooth (H.stationary_smooth i)
  let a : ℝ × M → ℝ × ℝ × M := fun z => (z.1,0,z.2)
  have ha : ContMDiff (ModelWithCorners.prod IR IM) (ModelWithCorners.prod IR (ModelWithCorners.prod IR IM)) ∞ a :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
  exact ⟨h.1.preimage ha.continuous,h.2.comp ha.contMDiffOn (fun _ hz => hz)⟩

theorem clock_zero (i : Fin n) (x : M) : H.clock i 0 x = x :=
  (actualMaximalTimeDomain_initial (H.stationary_smooth i) 0 x).2

theorem clock_ode (i : Fin n) (x : M) {t : ℝ} (ht : t ∈ H.domain i x) :
    HasMFDerivAt IR IM (fun r => H.clock i r x) t
      (timeLine (D := E) ((H.field i).atPoint (H.clock i t x))) :=
  actualMaximalTimeEval_solves (H.stationary_smooth i) 0 x t ht

/-- The literal Hamiltonian first integrals are constant on the whole
actual maximal interval, including negative times. -/
theorem clock_integral (i j : Fin n) (x : M) {t : ℝ} (ht : t ∈ H.domain i x) :
    H.f j (H.clock i t x) = H.f j x := by
  let U := H.domain i x
  let g : ℝ → ℝ := H.f j ∘ (fun r => H.clock i r x)
  have hD (r : ℝ) (hr : r ∈ U) : HasDerivAt g 0 r := by
    have hX := H.clock_ode i x hr
    have hF := ((H.hamiltonian j).1.mdifferentiableAt (by simp) :
      MDifferentiableAt IM IR (H.f j) (H.clock i r x)).hasMFDerivAt
    have hh := (hF.comp r hX).hasFDerivAt.hasDerivAt
    change HasDerivAt g (mfderiv IM IR (H.f j) (H.clock i r x)
      (timeLine (D := E) ((H.field i).atPoint (H.clock i r x)) 1)) r at hh
    rw [timeLine_apply,one_smul,H.differential_num] at hh
    exact hh
  have hC : IsPreconnected U :=
    isPreconnected_iff_ordConnected.mpr (actualMaximalTimeDomain_ordConnected _ _ _)
  have h0 : (0:ℝ) ∈ U := (actualMaximalTimeDomain_initial (H.stationary_smooth i) 0 x).1
  have he := (actualMaximalTimeDomain_open (H.stationary i) 0 x).is_const_of_deriv_eq_zero hC
    (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hD r hr).deriv) ht h0
  exact he.trans (congrArg (H.f j) (H.clock_zero i x))

/-- Completeness is only demanded from points on the same named level.
It is existence of native all-real integral curves, not a flow law,
joint smoothness, a choice of curves, or any ambient completeness. -/
def CompleteOnLevel (c : Y) : Prop :=
  ∀ (i : Fin n) (p : H.level c), ∃ γ : ℝ → M, γ 0 = p.val ∧
    IsMIntegralCurve (I := IM) γ (H.field i).atPoint

theorem clock_complete {c : Y} (hc : H.CompleteOnLevel c) (i : Fin n) (p : H.level c) :
    H.domain i p.val = univ := by
  obtain ⟨γ,h0,hγ⟩ := hc i p
  have hd : ActualTimeSolutionOn (H.stationary i) univ γ :=
    fun t _ => hγ t
  have hh := actualMaximalTimeEval_extends (H.stationary_smooth i)
    isOpen_univ ordConnected_univ (mem_univ (0:ℝ)) γ hd h0
  exact Subset.antisymm (subset_univ _) hh.1

/-- The flow lives on the same actual smooth level. Off the level
the ambient maximal flow need not be complete. -/
def clockOnLevel {c : Y} (hc : H.CompleteOnLevel c) (i : Fin n) (t : ℝ) (p : H.level c) :
    H.level c :=
  ⟨H.clock i t p.val,funext (fun j => (H.clock_integral i j p.val
    (H.clock_complete hc i p ▸ mem_univ t)).trans (congrFun p.property j))⟩

theorem clockOnLevel_zero {c : Y} (hc : H.CompleteOnLevel c)
    (i : Fin n) (p : H.level c) : H.clockOnLevel hc i 0 p = p :=
  Subtype.ext (H.clock_zero i p.val)

/-- Intrinsic C-infinity for the actual inherited atlas, jointly
in time and initial point on the exact original fiber. -/
theorem clockOnLevel_smooth {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c) (i : Fin n) :
    letI := D.chartedSpace
    ContMDiff (ModelWithCorners.prod IR IY) IY ∞ (fun z : ℝ × H.level c => H.clockOnLevel hc i z.1 z.2) := by
  letI := D.chartedSpace
  letI := D.isManifold
  letI : ChartedSpace (ℝ × Y) (ℝ × H.level c) := prodChartedSpace ℝ ℝ Y (H.level c)
  let B : ℝ × H.level c → ℝ × M := fun z => (z.1,z.2.val)
  have hB : ContMDiff (ModelWithCorners.prod IR IY) (ModelWithCorners.prod IR IM) ∞ B :=
    contMDiff_fst.prodMk (D.inclusion_contMDiff.comp contMDiff_snd)
  let g : ℝ × H.level c → H.level c := fun z => H.clockOnLevel hc i z.1 z.2
  rw [←modelWithCornersSelf_prod]
  refine D.contMDiff_lift g (fun z => ?_)
  have hBz : B z ∈ H.domainSet i := by
    change z.1 ∈ H.domain i z.2.val
    rw [H.clock_complete hc i z.2]
    exact mem_univ _
  have h := H.clock_open_smooth i
  rw [modelWithCornersSelf_prod]
  exact ((h.2 (B z) hBz).contMDiffAt (h.1.mem_nhds hBz)).comp z (hB z)

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.differential_num
#print axioms ActualJointHamiltonianData.clock_integral
#print axioms ActualJointHamiltonianData.clock_complete
#print axioms ActualJointHamiltonianData.clockOnLevel_smooth
end CannasHarness.Smooth.Ch18JointRegular
