import CannasHarness.Chapter20NativeHamiltonianPatch

/-!
Cannas da Silva §20.3, PDF131 p.123 b001, b002, b004 and b005:
the actual same native inverse and Hamiltonian are compatible across any
two supplied genuine chart patches. This proves equality of their local
value germs and of the original cotangent manifold derivative. It does
not install a global Legendre map or Hamiltonian.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Topology Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CannasHarness.Chapter20NativeHamiltonianOverlap

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeFiberLegendre
open CannasHarness.Chapter20NativeLegendrePartial
open CannasHarness.Chapter20NativeHamiltonianPatch

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TR" => TangentBundle IE M
local notation "D" => Covector E
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,D)
local notation "CR" => NativeCot (E := E) (M := M)

/-- Independently supplied hypotheses over one actual base chart. This
records evidence only, and does not change the original manifold carriers. -/
structure PatchData (F : TR → ℝ) where
  center : M
  smoothOn : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) center).source
  fibersBijective : FibersBijective (chartAt E center).target (chartLagrangian center F)
  fibersRegular : FibersRegular (chartAt E center).target (chartLagrangian center F)

namespace PatchData

abbrev nativeChart {F : TR → ℝ} (a : PatchData (E := E) (M := M) F) : PartialEquiv CR (E × D) :=
  cotExtChart (E := E) a.center

abbrev coordinateH {F : TR → ℝ} (a : PatchData (E := E) (M := M) F) : E × D → ℝ :=
  hamiltonianOn (chartAt E a.center).target (chartLagrangian a.center F) a.fibersBijective

def overlap {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) : Set CR :=
  {w | w.proj ∈ (chartAt E a.center).source ∧ w.proj ∈ (chartAt E b.center).source}

theorem overlap_eq_chart_sources {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) :
    a.overlap b = a.nativeChart.source ∩ b.nativeChart.source := by
  change a.overlap b = (cotExtChart (E := E) a.center).source ∩
    (cotExtChart (E := E) b.center).source
  rw [cotExtChart_source_patch,cotExtChart_source_patch]
  rfl

theorem nativeChart_open_source {F : TR → ℝ} (a : PatchData (E := E) (M := M) F) : IsOpen a.nativeChart.source := by
  change IsOpen (cotExtChart (E := E) a.center).source
  rw [cotExt_toPartialEquiv]
  exact (cotChart (E := E) a.center).open_source

theorem overlap_open {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) : IsOpen (a.overlap b) := by
  rw [a.overlap_eq_chart_sources b]
  exact a.nativeChart_open_source.inter b.nativeChart_open_source

variable [CompleteSpace E]

abbrev partialLegendre {F : TR → ℝ} (a : PatchData (E := E) (M := M) F) : OpenPartialHomeomorph TR CR :=
  nativeLegendrePatch a.center F a.smoothOn a.fibersBijective a.fibersRegular

abbrev originalH {F : TR → ℝ} (a : PatchData (E := E) (M := M) F) : CR → ℝ :=
  nativeHamiltonianPatch a.center F a.smoothOn a.fibersBijective a.fibersRegular

theorem inverse_base {F : TR → ℝ} (a : PatchData (E := E) (M := M) F) (w : CR) (hw : w.proj ∈ (chartAt E a.center).source) :
    (a.partialLegendre.symm w).proj = w.proj :=
  nativeLegendrePatch_inverse_base a.center F a.smoothOn a.fibersBijective a.fibersRegular w hw

/-- The selected inverse is a solution of the same physical cotangent
equation, before comparing charts or chart representations. -/
theorem inverse_solves_actual_fiber_equation {F : TR → ℝ} (a : PatchData (E := E) (M := M) F) (w : CR)
    (hw : w.proj ∈ (chartAt E a.center).source) :
    nativeFiberDerivative F (a.partialLegendre.symm w) = w := by
  let z := a.partialLegendre.symm w
  have hwT : w ∈ a.partialLegendre.target := by
    rw [(nativeLegendrePatch_domains a.center F a.smoothOn a.fibersBijective a.fibersRegular).2]
    exact hw
  have hz : z.proj ∈ (chartAt E a.center).source := (a.inverse_base w hw).symm ▸ hw
  have hp := a.partialLegendre.right_inv hwT
  change nativeLegendrePatchEquiv a.center F a.smoothOn a.fibersBijective a.fibersRegular z = w at hp
  rwa [nativeLegendrePatchEquiv_eq_fiber a.center F a.smoothOn a.fibersBijective a.fibersRegular z hz] at hp

/-- The two independent local choices give the same actual vector, even
when their chart centers and fiber hypotheses are supplied separately. -/
theorem inverse_agrees_on_overlap {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) (w : CR)
    (h : w ∈ a.overlap b) :
    a.partialLegendre.symm w = b.partialLegendre.symm w := by
  obtain ⟨z0,_,hU⟩ := nativeLegendrePatch_unique_fiber_solution a.center F
    a.smoothOn a.fibersBijective a.fibersRegular w h.1
  exact (hU _ ⟨a.inverse_base w h.1,a.inverse_solves_actual_fiber_equation w h.1⟩).trans
    (hU _ ⟨b.inverse_base w h.2,b.inverse_solves_actual_fiber_equation w h.2⟩).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] [CompleteSpace E] in
/-- Transport uses only actual base equality; it is insensitive to the
particular certificates used to write the dependent evaluation. -/
theorem sameFiberPair_eq_of_vector_eq (w : CR) (z z' : TR)
    (h : z = z') (hz : z.proj = w.proj) (hz' : z'.proj = w.proj) :
    sameFiberPair w z hz = sameFiberPair w z' hz' := by
  subst z'
  rfl

theorem native_H_agrees_on_overlap {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) (w : CR)
    (h : w ∈ a.overlap b) : a.originalH w = b.originalH w := by
  have hI := a.inverse_agrees_on_overlap b w h
  have hvA := nativeHamiltonianPatch_value a.center F a.smoothOn a.fibersBijective a.fibersRegular w h.1
  have hvB := nativeHamiltonianPatch_value b.center F b.smoothOn b.fibersBijective b.fibersRegular w h.2
  have hPair := sameFiberPair_eq_of_vector_eq w _ _ hI (a.inverse_base w h.1) (b.inverse_base w h.2)
  exact hvA.trans ((congrArg₂ (· - ·) hPair (congrArg F hI)).trans hvB.symm)

theorem native_H_same_germ_on_overlap {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) (w : CR) (h : w ∈ a.overlap b) :
    a.originalH =ᶠ[𝓝 w] b.originalH := by
  filter_upwards [(a.overlap_open b).mem_nhds h] with w' hw'
  exact a.native_H_agrees_on_overlap b w' hw'

/-- The actual manifold derivative at a covector is computed by the exact
coordinate Hamiltonian derivative and the derivative of its true native
cotangent chart. This uses equality on an open neighborhood, not a single
point or an assertion about the defaults outside the patch. -/
theorem native_H_mfderiv_actual_chart {F : TR → ℝ} (a : PatchData (E := E) (M := M) F) (w : CR)
    (hw : w.proj ∈ (chartAt E a.center).source) :
    mfderiv IC 𝓘(ℝ,ℝ) a.originalH w =
      (fderiv ℝ a.coordinateH (a.nativeChart w)).comp
        (mfderiv IC 𝓘(ℝ,E × D) (a.nativeChart : CR → E × D) w) := by
  have hsrc : w ∈ a.nativeChart.source := by
    change w ∈ (cotExtChart (E := E) a.center).source
    rw [cotExtChart_source_patch]
    exact hw
  have hT : a.nativeChart w ∈ cotangentProduct (chartAt E a.center).target E := by
    have h := a.nativeChart.map_source hsrc
    change a.nativeChart w ∈ (cotExtChart (E := E) a.center).target at h
    rwa [cotExtChart_target_product] at h
  have hD : DifferentiableAt ℝ a.coordinateH (a.nativeChart w) := by
    have h := hamiltonianOn_smooth (chartAt E a.center).target (chartLagrangian a.center F)
      (chartAt E a.center).open_target (chartLagrangian_smooth_on a.center F a.smoothOn)
      a.fibersBijective a.fibersRegular
    exact (h.contDiffAt ((open_cotangentProduct (V := E) _
      (chartAt E a.center).open_target).mem_nhds hT)).differentiableAt (by simp)
  have hN : a.originalH =ᶠ[𝓝 w] a.coordinateH ∘ (a.nativeChart : CR → E × D) := by
    filter_upwards [a.nativeChart_open_source.mem_nhds hsrc] with v hv
    have hv' : v.proj ∈ (chartAt E a.center).source := by
      change v ∈ (cotExtChart (E := E) a.center).source at hv
      rwa [cotExtChart_source_patch] at hv
    exact nativeHamiltonianPatch_actual_chart a.center F a.smoothOn a.fibersBijective a.fibersRegular v hv'
  have hS : w ∈ (chartAt (ModelProd E D) (zeroCot (E := E) a.center)).source := by
    change w ∈ (cotExtChart (E := E) a.center).source at hsrc
    rwa [cotExtChart,extChartAt_source] at hsrc
  have hC : MDifferentiableAt IC 𝓘(ℝ,E × D) (a.nativeChart : CR → E × D) w :=
    mdifferentiableAt_extChartAt (I := IC) (x := zeroCot (E := E) a.center) hS
  have hcomp := mfderiv_comp (I := IC) (I' := 𝓘(ℝ,E × D)) (I'' := 𝓘(ℝ,ℝ)) w
    hD.mdifferentiableAt hC
  rw [mfderiv_eq_fderiv] at hcomp
  exact (hN.mfderiv_eq (I := IC) (I' := 𝓘(ℝ,ℝ))).trans hcomp

/-- Equality of the actual tangent maps of the two scalar functions on
the identical native cotangent tangent fiber. -/
theorem native_H_mfderiv_agrees_on_overlap {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) (w : CR)
    (h : w ∈ a.overlap b) :
    mfderiv IC 𝓘(ℝ,ℝ) a.originalH w = mfderiv IC 𝓘(ℝ,ℝ) b.originalH w :=
  (a.native_H_same_germ_on_overlap b w h).mfderiv_eq

/-- Both genuinely different coordinate computations give the same
covector on this one native cotangent tangent fiber. -/
theorem both_actual_chart_differentials_agree {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) (w : CR)
    (h : w ∈ a.overlap b) :
    (fderiv ℝ a.coordinateH (a.nativeChart w)).comp
      (mfderiv IC 𝓘(ℝ,E × D) (a.nativeChart : CR → E × D) w) =
    (fderiv ℝ b.coordinateH (b.nativeChart w)).comp
      (mfderiv IC 𝓘(ℝ,E × D) (b.nativeChart : CR → E × D) w) :=
  (a.native_H_mfderiv_actual_chart w h.1).symm.trans
    ((a.native_H_mfderiv_agrees_on_overlap b w h).trans (b.native_H_mfderiv_actual_chart w h.2))

#print axioms overlap_eq_chart_sources
#print axioms overlap_open
#print axioms inverse_solves_actual_fiber_equation
#print axioms inverse_agrees_on_overlap
#print axioms native_H_agrees_on_overlap
#print axioms native_H_same_germ_on_overlap
#print axioms native_H_mfderiv_actual_chart
#print axioms native_H_mfderiv_agrees_on_overlap
#print axioms both_actual_chart_differentials_agree

end PatchData
end CannasHarness.Chapter20NativeHamiltonianOverlap
