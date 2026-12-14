import CannasHarness.Chapter30MarkedEndpointFTC
import CannasHarness.Chapter24ActualDarbouxReductionRows
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Filter Function
open scoped Topology ContDiff

namespace CannasHarness.Chapter24ActualCyclicReconstruction
open Cannas.ActualCoisotropicAffine

/-- The signed integral is the actual convergent endpoint Riemann mesh
integral, not a measure-based integral inferred by a change of notation. -/
def reconstructedPosition (ν : ℝ → ℝ) (t₀ a₀ : ℝ) (t : ℝ) : ℝ :=
  a₀ + markedEndpointIntegral ν t₀ t

theorem reconstructedPosition_initial (ν : ℝ → ℝ) (t₀ a₀ : ℝ) :
    reconstructedPosition ν t₀ a₀ t₀ = a₀ := by
  rw [reconstructedPosition,marked_endpoint_integral_self,add_zero]

theorem reconstructedPosition_hasDerivWithinAt {J : Set ℝ} (hJ : IsCompact J) (hconv : Convex ℝ J)
    {ν : ℝ → ℝ} (hν : ContinuousOn ν J) (t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (reconstructedPosition ν t₀ a₀) (ν t) J t :=
  (marked_endpoint_integral_hasDerivWithinAt hJ hconv hν ht₀ ht).const_add a₀

theorem reconstructedPosition_hasDerivAt_interior {J : Set ℝ} (hJ : IsCompact J)
    (hconv : Convex ℝ J) {ν : ℝ → ℝ} (hν : ContinuousOn ν J)
    (t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) {t : ℝ} (ht : t ∈ interior J) :
    HasDerivAt (reconstructedPosition ν t₀ a₀) (ν t) t :=
  (reconstructedPosition_hasDerivWithinAt hJ hconv hν t₀ a₀ ht₀ (interior_subset ht)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)

theorem reconstructedPosition_unique {J : Set ℝ} (hJ : IsCompact J) (hconv : Convex ℝ J)
    {ν B : ℝ → ℝ} (hν : ContinuousOn ν J)
    (hB : ∀ t ∈ J, HasDerivWithinAt B (ν t) J t)
    (t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) (h₀ : B t₀ = a₀) :
    EqOn B (reconstructedPosition ν t₀ a₀) J := by
  intro t ht
  rw [reconstructedPosition,marked_endpoint_integral_eq_sub_of_hasDerivWithinAt
    hJ hconv hν hB ht₀ ht,h₀]
  abel


open Chapter24ActualDarbouxReductionRows

variable {n : ℕ}

/-- Keep the reduced position/momentum coordinates and the last momentum,
but genuinely erase the cyclic position. -/
def eraseCyclicPosition (z : Full n) : Reduced n × ℝ := (retained z,z.2.2)

/-- A genuine open ambient window and genuine open family domain.
No extension of the original H or of the local factor K is required. -/
structure CyclicFactorWindow (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ)
    (U : Set (Full n)) (O : Set (Reduced n × ℝ)) : Prop where
  openAmbient : IsOpen U
  openFamily : IsOpen O
  mapsFamily : MapsTo eraseCyclicPosition U O
  smoothFamily : ContDiffOn ℝ 1 K O
  factorsH : EqOn H (K ∘ eraseCyclicPosition) U

def eraseCyclicPositionL : Full n →L[ℝ] (Reduced n × ℝ) :=
  retainedL.prod ((ContinuousLinearMap.snd ℝ (N n) ℝ).comp
    (ContinuousLinearMap.snd ℝ (N n × ℝ) (N n × ℝ)))

def retainFamilyL : Reduced n →L[ℝ] (Reduced n × ℝ) :=
  (ContinuousLinearMap.id ℝ (Reduced n)).prod 0

def restrictedFamily (K : Reduced n × ℝ → ℝ) (c : ℝ) : Reduced n → ℝ :=
  fun r => K (r,c)

def momentumFamilyDirection : Reduced n × ℝ := (0,1)

def actualDiscardedSpeed (K : Reduced n × ℝ → ℝ) (c : ℝ) (r : Reduced n) : ℝ :=
  fderiv ℝ K (r,c) (momentumFamilyDirection : Reduced n × ℝ)

theorem actualDiscardedSpeed_continuousOn {J : Set ℝ} {O : Set (Reduced n × ℝ)}
    (K : Reduced n × ℝ → ℝ) (hO : IsOpen O) (hK : ContDiffOn ℝ 1 K O)
    (c : ℝ) (r : ℝ → Reduced n) (hr : ContinuousOn r J)
    (hPath : MapsTo (fun t => (r t,c)) J O) :
    ContinuousOn (fun t => actualDiscardedSpeed K c (r t)) J := by
  have hq : ContinuousOn (fun t => (r t,c)) J := hr.prodMk continuousOn_const
  exact ((hK.continuousOn_fderiv_of_isOpen hO (by simp)).comp hq hPath).clm_apply
    continuousOn_const

private theorem familyHasFDerivAt {O : Set (Reduced n × ℝ)}
    (K : Reduced n × ℝ → ℝ) (hO : IsOpen O) (hK : ContDiffOn ℝ 1 K O)
    {p : Reduced n × ℝ} (hp : p ∈ O) : HasFDerivAt K (fderiv ℝ K p) p :=
  ((hK.differentiableOn (by simp) p hp).differentiableAt (hO.mem_nhds hp)).hasFDerivAt

private theorem factorHasFDerivAt {U : Set (Full n)} {O : Set (Reduced n × ℝ)}
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ) (F : CyclicFactorWindow H K U O)
    {z : Full n} (hz : z ∈ U) :
    HasFDerivAt H ((fderiv ℝ K (eraseCyclicPosition z)).comp eraseCyclicPositionL) z := by
  have hE : H =ᶠ[𝓝 z] K ∘ eraseCyclicPosition := by
    filter_upwards [F.openAmbient.mem_nhds hz] with w hw
    exact F.factorsH hw
  have hD := familyHasFDerivAt K F.openFamily F.smoothFamily (F.mapsFamily hz)
  have e : HasFDerivAt eraseCyclicPosition (eraseCyclicPositionL :
      Full n →L[ℝ] (Reduced n × ℝ)) z := eraseCyclicPositionL.hasFDerivAt
  exact (hD.comp z e).congr_of_eventuallyEq hE

private theorem retainedFamilyHasFDerivAt {O : Set (Reduced n × ℝ)}
    (K : Reduced n × ℝ → ℝ) (hO : IsOpen O) (hK : ContDiffOn ℝ 1 K O)
    (c : ℝ) (r : Reduced n) (hrO : (r,c) ∈ O) :
    HasFDerivAt (restrictedFamily K c) ((fderiv ℝ K (r,c)).comp retainFamilyL) r := by
  have hD := familyHasFDerivAt K hO hK hrO
  have hf : HasFDerivAt (fun q : Reduced n => (q,c)) retainFamilyL r :=
    (hasFDerivAt_id r).prodMk (hasFDerivAt_const c r)
  exact hD.comp r hf

/-- The actual discarded velocity computed from the original H is the
same speed at each cyclic representative lying in the honest local window. -/
theorem actualDiscardedSpeed_is_original_partial {U : Set (Full n)} {O : Set (Reduced n × ℝ)}
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ) (F : CyclicFactorWindow H K U O)
    (r : Reduced n) (a c : ℝ) (hz : fixedSlice a c r ∈ U) :
    fderiv ℝ H (fixedSlice a c r) (lastMomentum : Full n) = actualDiscardedSpeed K c r := by
  rw [(factorHasFDerivAt H K F hz).fderiv]
  rfl

def reconstructedVelocity (Y : Reduced n) (ν : ℝ) : Full n :=
  ((Y.1,ν),(Y.2,0))

private theorem linear_eval_split (L : (Reduced n × ℝ) →L[ℝ] ℝ) (w : Reduced n) (u : ℝ) :
    L (w,u) = L (w,0) + u * L ((0,1) : Reduced n × ℝ) := by
  have h : (w,u) = (w,0) + u • ((0,1) : Reduced n × ℝ) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [h,map_add,map_smul]
  rfl

/-- Converse to the projected tangent equation: the given reduced
Hamilton tangent plus the actual discarded velocity has the original
full Hamiltonian pairing within the specific factor window. -/
theorem liftedVelocity_actualHamilton {U : Set (Full n)} {O : Set (Reduced n × ℝ)}
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ) (F : CyclicFactorWindow H K U O)
    (r : Reduced n) (a c : ℝ) (hz : fixedSlice a c r ∈ U) (Y : Reduced n)
    (hY : ∀ v, reducedDarboux Y v = fderiv ℝ (restrictedFamily K c) r v)
    (w : Full n) :
    fullDarboux (reconstructedVelocity Y (actualDiscardedSpeed K c r)) w =
      fderiv ℝ H (fixedSlice a c r) w := by
  rw [(factorHasFDerivAt H K F hz).fderiv]
  change reducedDarboux Y (retained w) + actualDiscardedSpeed K c r * w.2.2 -
      w.1.2 * 0 = fderiv ℝ K (r,c) (retained w,w.2.2)
  have hrO : (r,c) ∈ O := F.mapsFamily hz
  rw [mul_zero,sub_zero,hY,(retainedFamilyHasFDerivAt K F.openFamily F.smoothFamily c r hrO).fderiv,
    linear_eval_split (fderiv ℝ K (r,c))]
  change fderiv ℝ K (r,c) (retained w,0) +
    actualDiscardedSpeed K c r * w.2.2 =
    fderiv ℝ K (r,c) (retained w,0) + w.2.2 * actualDiscardedSpeed K c r
  rw [mul_comm (actualDiscardedSpeed K c r)]

def reconstructedCyclicLift
    (K : Reduced n × ℝ → ℝ) (r : ℝ → Reduced n)
    (c t₀ a₀ : ℝ) (t : ℝ) : Full n :=
  fixedSlice (reconstructedPosition (fun u => actualDiscardedSpeed K c (r u)) t₀ a₀ t) c (r t)

private theorem prodDerivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set ℝ} {a : ℝ}
    {f : ℝ → E} {g : ℝ → F} {df : E} {dg : F}
    (hf : HasDerivWithinAt f df J a) (hg : HasDerivWithinAt g dg J a) :
    HasDerivWithinAt (fun t => (f t,g t)) (df,dg) J a := by
  simpa [ContinuousLinearMap.smulRight_apply] using
    (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt).hasDerivWithinAt

/-- The constructed lift has a genuine native time derivative throughout
the indicated compact convex time set, with the original signed velocity. -/
theorem reconstructedCyclicLift_hasDerivWithinAt {J : Set ℝ} {O : Set (Reduced n × ℝ)}
    (hJ : IsCompact J) (hconv : Convex ℝ J)
    (K : Reduced n × ℝ → ℝ) (hO : IsOpen O) (hK : ContDiffOn ℝ 1 K O)
    (r Y : ℝ → Reduced n) (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (c t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) (hPath : MapsTo (fun t => (r t,c)) J O)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (reconstructedCyclicLift K r c t₀ a₀)
      (reconstructedVelocity (Y t) (actualDiscardedSpeed K c (r t))) J t := by
  have hν := actualDiscardedSpeed_continuousOn K hO hK c r
    (fun s hs => (hr s hs).continuousWithinAt) hPath
  have hA := reconstructedPosition_hasDerivWithinAt hJ hconv hν t₀ a₀ ht₀ ht
  have hp := (ContinuousLinearMap.fst ℝ (N n) (N n)).hasFDerivAt.comp_hasDerivWithinAt t (hr t ht)
  have hq := (ContinuousLinearMap.snd ℝ (N n) (N n)).hasFDerivAt.comp_hasDerivWithinAt t (hr t ht)
  exact prodDerivative (prodDerivative hp hA)
    (prodDerivative hq (hasDerivWithinAt_const t J c))

/-- Wherever the constructed curve lies in the actual factor window, this
native derivative is Hamiltonian for the original H (not a replacement H). -/
theorem reconstructedCyclicLift_actualHamilton {J : Set ℝ} {U : Set (Full n)}
    {O : Set (Reduced n × ℝ)} (hJ : IsCompact J) (hconv : Convex ℝ J)
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ) (F : CyclicFactorWindow H K U O)
    (r Y : ℝ → Reduced n) (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (c t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) (hPath : MapsTo (fun t => (r t,c)) J O)
    (hY : ∀ t ∈ J, ∀ v, reducedDarboux (Y t) v = fderiv ℝ (restrictedFamily K c) (r t) v)
    {t : ℝ} (ht : t ∈ J) (hz : reconstructedCyclicLift K r c t₀ a₀ t ∈ U) :
    let X := reconstructedVelocity (Y t) (actualDiscardedSpeed K c (r t))
    HasDerivWithinAt (reconstructedCyclicLift K r c t₀ a₀) X J t ∧
      ∀ w, fullDarboux X w = fderiv ℝ H (reconstructedCyclicLift K r c t₀ a₀ t) w := by
  exact ⟨reconstructedCyclicLift_hasDerivWithinAt hJ hconv K F.openFamily F.smoothFamily
      r Y hr c t₀ a₀ ht₀ hPath ht,
    liftedVelocity_actualHamilton H K F (r t)
      (reconstructedPosition (fun u => actualDiscardedSpeed K c (r u)) t₀ a₀ t) c hz (Y t) (hY t ht)⟩

/-- Uniqueness for other genuine Hamiltonian lifts of the same retained
curve at the same fixed momentum and same initial cyclic position, if
the other lift lies in the factor window on the entire time set. -/
theorem reconstructedCyclicLift_unique {J : Set ℝ} {U : Set (Full n)}
    {O : Set (Reduced n × ℝ)} (hJ : IsCompact J) (hconv : Convex ℝ J)
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ) (F : CyclicFactorWindow H K U O)
    (r : ℝ → Reduced n) (hr : ContinuousOn r J)
    (c t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J)
    (B : ℝ → ℝ) (h₀ : B t₀ = a₀)
    (hB : ∀ t ∈ J, fixedSlice (B t) c (r t) ∈ U)
    (hBH : ∀ t ∈ J, ∃ X : Full n,
      HasDerivWithinAt (fun s => fixedSlice (B s) c (r s)) X J t ∧
        ∀ w, fullDarboux X w = fderiv ℝ H (fixedSlice (B t) c (r t)) w) :
    EqOn (fun t => fixedSlice (B t) c (r t)) (reconstructedCyclicLift K r c t₀ a₀) J := by
  let ν : ℝ → ℝ := fun t => actualDiscardedSpeed K c (r t)
  let posL : Full n →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (N n) ℝ).comp
    (ContinuousLinearMap.fst ℝ (N n × ℝ) (N n × ℝ))
  have hPath : MapsTo (fun t => (r t,c)) J O := fun t ht => F.mapsFamily (hB t ht)
  have hν : ContinuousOn ν J :=
    actualDiscardedSpeed_continuousOn K F.openFamily F.smoothFamily c r hr hPath
  have hder (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt B (ν t) J t := by
    obtain ⟨X,hX,hHX⟩ := hBH t ht
    have h1 : X.1.2 = ν t := by
      rw [(actual_last_Darboux_tangent_rows _ _ hHX).1,
        actualDiscardedSpeed_is_original_partial H K F (r t) (B t) c (hB t ht)]
    have hProjected : HasDerivWithinAt B (X.1.2) J t :=
      posL.hasFDerivAt.comp_hasDerivWithinAt t hX
    rwa [h1] at hProjected
  have he := reconstructedPosition_unique hJ hconv hν hder t₀ a₀ ht₀ h₀
  intro t ht
  exact congrArg (fun a => fixedSlice a c (r t)) (he ht)


/-- A valid initial phase point ensures the constructed lift stays in
the actual ambient window near its marked clock, within the supplied time
set. No new trajectory outside that window is asserted. -/
theorem reconstructedCyclicLift_near_initial {J : Set ℝ} {U : Set (Full n)}
    {O : Set (Reduced n × ℝ)} (hJ : IsCompact J) (hconv : Convex ℝ J)
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ) (F : CyclicFactorWindow H K U O)
    (r Y : ℝ → Reduced n) (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (c t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) (hPath : MapsTo (fun t => (r t,c)) J O)
    (hinit : fixedSlice a₀ c (r t₀) ∈ U) :
    ∀ᶠ t in 𝓝[J] t₀, reconstructedCyclicLift K r c t₀ a₀ t ∈ U := by
  have hstart : reconstructedCyclicLift K r c t₀ a₀ t₀ = fixedSlice a₀ c (r t₀) := by
    rw [reconstructedCyclicLift,reconstructedPosition_initial]
  have hcont : ContinuousWithinAt (reconstructedCyclicLift K r c t₀ a₀) J t₀ :=
    (reconstructedCyclicLift_hasDerivWithinAt hJ hconv K F.openFamily F.smoothFamily
      r Y hr c t₀ a₀ ht₀ hPath ht₀).continuousWithinAt
  have hmem : reconstructedCyclicLift K r c t₀ a₀ t₀ ∈ U := by rw [hstart]; exact hinit
  exact hcont.eventually (F.openAmbient.mem_nhds hmem)

#print axioms reconstructedCyclicLift_near_initial

#print axioms reconstructedPosition_hasDerivWithinAt
#print axioms reconstructedPosition_hasDerivAt_interior
#print axioms reconstructedPosition_unique
#print axioms actualDiscardedSpeed_is_original_partial
#print axioms liftedVelocity_actualHamilton
#print axioms reconstructedCyclicLift_hasDerivWithinAt
#print axioms reconstructedCyclicLift_actualHamilton
#print axioms reconstructedCyclicLift_unique

end CannasHarness.Chapter24ActualCyclicReconstruction
