import CannasHarness.Chapter28CompactLocalSuspension
import CannasHarness.Chapter28NativeCompactEuclideanFlow

/-! TRUE actual all-window local flow. A compact suspension is integrated
by native signed Picard and compact-support globalization; compact-tube
shrinking keeps all original local trajectories on one domain. Clock
readout is PROVED to be the original elapsed time, not a reparametrization. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualLocalAllWindowFlow
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactLocalSuspension
open CannasHarness.Chapter28NativeCompactEuclideanFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def openWindow : Set ℝ := Ioo (-1/4) (5/4)
def closedWindow : Set ℝ := Icc (-1/4) (5/4)
def clockWindow : Set ℝ := Ioo (-1/2) (3/2)

theorem closedWindow_subset_clockWindow : closedWindow ⊆ clockWindow := by
  intro t ht
  exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

theorem unitInterval_subset_openWindow : Icc (0 : ℝ) 1 ⊆ openWindow := by
  intro t ht
  exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

/-- Every field is OUTPUT data from the actual construction. The local
map is literally the second coordinate of this native ambient flow. -/
structure ActualAllWindowFlow (X : ℝ × E → E) (U : Set E) where
  tube : Set E
  tube_open : IsOpen tube
  tube_zero : (0 : E) ∈ tube
  tube_subset : tube ⊆ U
  field : ℝ × E → ℝ × E
  field_smooth : ContDiff ℝ ∞ field
  field_actual : ∀ q ∈ clockWindow ×ˢ tube, field q = (1,X q)
  ambient : Isotopy (ℝ × E) (ℝ × E)
  ambient_smooth : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) ↦ ambient.atTime z.1 z.2)
  ambient_derivative : ∀ t : ℝ, ∀ q : ℝ × E,
    HasDerivAt (fun s : ℝ ↦ ambient.atTime s q) (field (ambient.atTime t q)) t
  ambient_group : ∀ s t : ℝ, ∀ q : ℝ × E,
    ambient.atTime (s+t) q = ambient.atTime s (ambient.atTime t q)
  domain : Set E
  domain_open : IsOpen domain
  domain_zero : (0 : E) ∈ domain
  domain_subset : domain ⊆ tube
  paths : ∀ t ∈ closedWindow, ∀ x ∈ domain, ambient.atTime t (0,x) ∈ clockWindow ×ˢ tube
  center : ∀ t ∈ clockWindow, ambient.atTime t (0,0) = (t,0)
  clock : ∀ t ∈ openWindow, ∀ x ∈ domain, (ambient.atTime t (0,x)).1 = t

def actualTimeMap {X : ℝ × E → E} {U : Set E} (C : ActualAllWindowFlow X U) : ℝ × E → E :=
  fun q ↦ (C.ambient.atTime q.1 (0,q.2)).2

/-- The genuine locally original flow exists for the ENTIRE closed unit
interval, on a SINGLE true open initial-point neighborhood. Actual zero
values at the origin, not a completeness hypothesis, anchor the tube. -/
theorem exists_actual_all_window_flow {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (X : ℝ × E → E) (hX : ContDiffOn ℝ ∞ X (Ioo (-1 : ℝ) 2 ×ˢ U))
    (hX0 : ∀ t ∈ clockWindow, X (t,0) = 0) :
    Nonempty (ActualAllWindowFlow X U) := by
  obtain ⟨N,hN,h0N,hNU,K,hK,V,hV,hZero,hActual⟩ := exists_compact_local_suspension hU h0 X hX
  obtain ⟨ρ,hSmooth,hDer,hGrp,_hCurve⟩ := exists_actual_compact_flow V hV K hK hZero
  have hVF := coefficient_native_smooth V hV
  have hLine : IsMIntegralCurveOn (I := 𝓘(ℝ,ℝ × E)) (fun t : ℝ ↦ (t,(0 : E))) V clockWindow := by
    intro t ht
    have he : V (t,(0 : E)) = (1,0) := by rw [hActual (t,0) ⟨ht,h0N⟩,hX0 t ht]
    rw [he]
    exact (((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : E))).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
  have hRho : IsMIntegralCurveOn (I := 𝓘(ℝ,ℝ × E)) (fun t ↦ ρ.atTime t (0,0)) V clockWindow := by
    intro t _ht
    exact ((hDer t (0,0)).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
  have hCenter (t : ℝ) (ht : t ∈ clockWindow) : ρ.atTime t (0,0) = (t,0) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (show (0 : ℝ) ∈ Ioo (-1/2 : ℝ) (3/2) from ⟨by norm_num,by norm_num⟩)
      (hVF.of_le (by simp)) hRho hLine (ρ.starts (0,0)) ht
  let A : ℝ × E → ℝ × E := fun q ↦ ρ.atTime q.1 (0,q.2)
  have hA : ContDiff ℝ ∞ A :=
    hSmooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  let O : Set (ℝ × E) := A ⁻¹' (clockWindow ×ˢ N)
  have hO : IsOpen O := (isOpen_Ioo.prod hN).preimage hA.continuous
  have hLineO : closedWindow ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hx0 : x = 0 := mem_singleton_iff.mp hx
    subst x
    change ρ.atTime t (0,0) ∈ clockWindow ×ˢ N
    rw [hCenter t (closedWindow_subset_clockWindow ht)]
    exact ⟨closedWindow_subset_clockWindow ht,h0N⟩
  obtain ⟨S,B,_hS,hB,hIS,h0B,hSB⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO hLineO
  let D := B ∩ N
  have hD : IsOpen D := hB.inter hN
  have h0D : (0 : E) ∈ D := ⟨h0B (mem_singleton 0),h0N⟩
  have hPaths (t : ℝ) (ht : t ∈ closedWindow) (x : E) (hx : x ∈ D) :
      ρ.atTime t (0,x) ∈ clockWindow ×ˢ N :=
    hSB (show (t,x) ∈ S ×ˢ B from ⟨hIS ht,hx.1⟩)
  have hClock (t : ℝ) (ht : t ∈ openWindow) (x : E) (hx : x ∈ D) : (ρ.atTime t (0,x)).1 = t := by
    let a : ℝ → ℝ := fun s ↦ (ρ.atTime s (0,x)).1
    have ha : IsMIntegralCurveOn (I := 𝓘(ℝ,ℝ)) a (fun _ ↦ (1 : ℝ)) openWindow := by
      intro s hs
      have hp := hPaths s (Ioo_subset_Icc_self hs) x hx
      have he : (V (ρ.atTime s (0,x))).1 = 1 := congrArg Prod.fst (hActual _ hp)
      have hd : HasDerivAt a 1 s := by
        have hh : HasDerivAt (fun u : ℝ ↦ (ρ.atTime u (0,x)).1)
            (V (ρ.atTime s (0,x))).1 s := (hDer s (0,x)).fst
        rwa [he] at hh
      exact hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hi : IsMIntegralCurveOn (I := 𝓘(ℝ,ℝ)) (id : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) openWindow := by
      intro s _hs
      exact (hasDerivAt_id s).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hInit : a 0 = id 0 := congrArg Prod.fst (ρ.starts (0,x))
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (show (0 : ℝ) ∈ Ioo (-1/4 : ℝ) (5/4) from ⟨by norm_num,by norm_num⟩)
      ((coefficient_native_smooth (fun _ : ℝ ↦ (1 : ℝ)) contDiff_const).of_le (by simp)) ha hi hInit ht
  exact ⟨⟨N,hN,h0N,hNU,V,hV,hActual,ρ,hSmooth,hDer,hGrp,D,hD,h0D,
    inter_subset_right,hPaths,hCenter,hClock⟩⟩

omit [FiniteDimensional ℝ E] in
theorem actualTimeMap_smooth {X : ℝ × E → E} {U : Set E} (C : ActualAllWindowFlow X U) :
    ContDiff ℝ ∞ (actualTimeMap C) :=
  (C.ambient_smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd

omit [FiniteDimensional ℝ E] in
theorem actualTimeMap_initial {X : ℝ × E → E} {U : Set E} (C : ActualAllWindowFlow X U) (x : E) :
    actualTimeMap C (0,x) = x := congrArg Prod.snd (C.ambient.starts (0,x))

omit [FiniteDimensional ℝ E] in
theorem actualTimeMap_center {X : ℝ × E → E} {U : Set E} (C : ActualAllWindowFlow X U)
    (t : ℝ) (ht : t ∈ openWindow) : actualTimeMap C (t,0) = 0 :=
  congrArg Prod.snd (C.center t (closedWindow_subset_clockWindow (Ioo_subset_Icc_self ht)))

omit [FiniteDimensional ℝ E] in
theorem actualTimeMap_stays {X : ℝ × E → E} {U : Set E} (C : ActualAllWindowFlow X U)
    (t : ℝ) (ht : t ∈ openWindow) (x : E) (hx : x ∈ C.domain) : actualTimeMap C (t,x) ∈ U :=
  C.tube_subset (C.paths t (Ioo_subset_Icc_self ht) x hx).2

omit [FiniteDimensional ℝ E] in
/-- TRUE elapsed-time ODE on a two-sided time-open strip containing both
unit endpoints, for the ORIGINAL local field, not only the cutoff. -/
theorem actualTimeMap_equation {X : ℝ × E → E} {U : Set E} (C : ActualAllWindowFlow X U)
    (t : ℝ) (ht : t ∈ openWindow) (x : E) (hx : x ∈ C.domain) :
    HasDerivAt (fun s : ℝ ↦ actualTimeMap C (s,x)) (X (t,actualTimeMap C (t,x))) t := by
  have hp := C.paths t (Ioo_subset_Icc_self ht) x hx
  have he := congrArg Prod.snd (C.field_actual _ hp)
  have hh : HasDerivAt (fun s : ℝ ↦ (C.ambient.atTime s (0,x)).2)
      (C.field (C.ambient.atTime t (0,x))).2 t := (C.ambient_derivative t (0,x)).snd
  rw [he] at hh
  change HasDerivAt (fun s : ℝ ↦ actualTimeMap C (s,x)) (X (C.ambient.atTime t (0,x))) t at hh
  apply hh.congr_deriv
  exact congrArg X (Prod.ext (C.clock t ht x hx) rfl)

omit [FiniteDimensional ℝ E] in
/-- Exact time slices are injective on the common original domain; this
uses the ACTUAL ambient diffeomorphism and the proved original clock. -/
theorem actualTimeMap_slice_injective {X : ℝ × E → E} {U : Set E} (C : ActualAllWindowFlow X U)
    (t : ℝ) (ht : t ∈ openWindow) : InjOn (fun x ↦ actualTimeMap C (t,x)) C.domain := by
  intro x hx y hy hxy
  have he : C.ambient.atTime t (0,x) = C.ambient.atTime t (0,y) :=
    Prod.ext ((C.clock t ht x hx).trans (C.clock t ht y hy).symm) hxy
  exact congrArg Prod.snd ((C.ambient.atTime t).injective he)

end CannasHarness.Chapter28ActualLocalAllWindowFlow
