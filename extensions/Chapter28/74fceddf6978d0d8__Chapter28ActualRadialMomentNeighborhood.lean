import CannasHarness.Chapter28RawEquivariantOrbitMoserComparison

/-! A GENUINE smaller G-invariant radially stable open neighborhood
inside an arbitrary achieved orbit comparison domain. Actual radial
paths stay inside that SAME domain; no connectedness assumption is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualRadialMomentNeighborhood
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28FlatActualOrbitHomotopy
open CannasHarness.Chapter28ActualTubeCompactControls
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N} (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance quotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube

def actualRadialCore (V : Set Q) : Set Q :=
  {q | ∀ t : Icc (0 : ℝ) 1,contraction P (t,q)∈V}

/-- Compact actual time, not arbitrary intersection of open subsets. -/
theorem actualRadialCore_open (V : Set Q) (hV : IsOpen V) : IsOpen (actualRadialCore P V) := by
  have h := compactParameterCore_open (univ : Set (Icc (0 : ℝ) 1)) isCompact_univ
    (contraction P) (contraction P).continuous V hV
  have he : compactParameterCore (univ : Set (Icc (0 : ℝ) 1)) (contraction P) V=actualRadialCore P V := by
    ext q
    constructor
    · intro hq t
      exact hq t (mem_univ t)
    · intro hq t _
      exact hq t
  exact he ▸ h

theorem actualRadialCore_subset (V : Set Q) : actualRadialCore P V⊆V := by
  intro q hq
  have h := hq ⟨0,⟨le_rfl,zero_le_one⟩⟩
  rwa [contraction_zero P] at h

theorem actualRadialCore_contains_orbit (V : Set Q) (hZV : zeroOrbit P.tube⊆V) :
    zeroOrbit P.tube⊆actualRadialCore P V := by
  intro q hq t
  rw [contraction_relative P t q hq]
  exact hZV hq

theorem actualRadialCore_invariant (V : Set Q)
    (hInv : ∀ (a : G) (q : Q),quotientAction P.tube a q∈V ↔ q∈V) (a : G) (q : Q) :
    quotientAction P.tube a q∈actualRadialCore P V ↔ q∈actualRadialCore P V := by
  constructor
  · intro h t
    have ht := h t
    rw [contraction_equivariant P t a q] at ht
    exact (hInv a (contraction P (t,q))).mp ht
  · intro h t
    rw [contraction_equivariant P t a q]
    exact (hInv a (contraction P (t,q))).mpr (h t)

/-- TRUE radial stability is derived using the actual scalar semigroup
law. It is NOT inferred from an arbitrary invariant open domain. -/
theorem actualRadialCore_radial (V : Set Q) (q : Q) (hq : q∈actualRadialCore P V)
    (r : ℝ) (hr : r∈Icc (0 : ℝ) 1) : radialMap P.tube r q∈actualRadialCore P V := by
  intro t
  have hs : |1-t.val|≤1 := by rw [abs_of_nonneg (by linarith [t.property.2])]; linarith [t.property.1]
  have hrr : |r|≤1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hprod0 : 0≤(1-t.val)*r := mul_nonneg (by linarith [t.property.2]) hr.1
  have hprod1 : (1-t.val)*r≤1 := by nlinarith [t.property.1,t.property.2,hr.1,hr.2]
  let u : Icc (0 : ℝ) 1 := ⟨1-(1-t.val)*r,⟨by linarith,by linarith⟩⟩
  have hu := hq u
  change radialMap P.tube (1-(1-(1-t.val)*r)) q∈V at hu
  have hn : 1-(1-(1-t.val)*r)=(1-t.val)*r := by ring
  rw [hn] at hu
  change radialMap P.tube (1-t.val) (radialMap P.tube r q)∈V
  rw [radialMap_mul P.tube (1-t.val) r (P.balanced _ hs) (P.balanced _ hrr)]
  exact hu

/-- Actual globally C-infinity orbit-relative path, with real time
flattening retained explicitly, from identity to the zero orbit. -/
def actualMomentRadialPath (pt : Q×ℝ) : Q := flatOrbitHomotopy P (pt.1,1-pt.2)

theorem actualMomentRadialPath_smooth : ContMDiff ((IE).prod IR) IE ∞ (actualMomentRadialPath P) :=
  (flatOrbitHomotopy_smooth P).comp (contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd))

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actualMomentRadialPath_zero (q : Q) : actualMomentRadialPath P (q,0)=q := by
  change flatOrbitHomotopy P (q,1-0)=q
  rw [sub_zero,flatOrbitHomotopy_one]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actualMomentRadialPath_one (q : Q) : actualMomentRadialPath P (q,1)=radialMap P.tube 0 q := by
  change flatOrbitHomotopy P (q,1-1)=radialMap P.tube 0 q
  rw [sub_self,flatOrbitHomotopy_zero]

theorem actualMomentRadialPath_endpoint (q : Q) : actualMomentRadialPath P (q,1)∈zeroOrbit P.tube := by
  rw [actualMomentRadialPath_one]
  have h := contraction_one_mem P q
  change radialMap P.tube (1-1) q∈zeroOrbit P.tube at h
  rwa [sub_self] at h

/-- All real path parameters stay inside the TRUE smaller radial core,
so no open-set connectedness or fictitious path is assumed. -/
theorem actualMomentRadialPath_stays (V : Set Q) (q : Q) (hq : q∈actualRadialCore P V) (t : ℝ) :
    actualMomentRadialPath P (q,t)∈actualRadialCore P V :=
  actualRadialCore_radial P V q hq (Real.smoothTransition (1-t))
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actualMomentRadialPath_relative (q : Q) (hq : q∈zeroOrbit P.tube) (t : ℝ) :
    actualMomentRadialPath P (q,t)=q := flatOrbitHomotopy_relative P q hq (1-t)

end CannasHarness.Chapter28ActualRadialMomentNeighborhood
