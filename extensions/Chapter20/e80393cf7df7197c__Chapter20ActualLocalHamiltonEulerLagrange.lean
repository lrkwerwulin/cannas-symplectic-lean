import CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
Cannas da Silva §20.3, PDF131 p.123 b004–b005 and PDF132 p.124 b001.
The actual local Hamiltonian has the printed first partials on its open
cotangent coordinates, and the literal signed equation is equivalent to
Euler–Lagrange along an actual supplied curve on its given time set.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CannasHarness.Chapter20ActualLocalHamiltonEulerLagrange

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20ActualLegendreHamiltonEquation
open CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Genuine cancellation for the actual restricted inverse and H at a point
of the original cotangent product. Only local F smoothness is used; the
vertical momentum identity is required only at the actual open inverse. -/
theorem local_hamiltonian_hasFDerivAt [CompleteSpace X] [CompleteSpace V]
    (U : Set X) (hU : IsOpen U) (F : X × V → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct U V))
    (hb : FibersBijective U F) (hnd : FibersRegular U F)
    {p : X × Covector V} (hp : p ∈ cotangentProduct U V) :
    HasFDerivAt (hamiltonianOn U F hb)
      (signedDifferential F (localInverse U F hb p)) p := by
  let I := localInverse U F hb
  let z : X × V := I p
  let vel : X × Covector V → V := fun q => (I q).2
  let DV : (X × Covector V) →L[ℝ] V := fderiv ℝ vel p
  let DF : (X × V) →L[ℝ] ℝ := fderiv ℝ F z
  let A := ContinuousLinearMap.fst ℝ X (Covector V)
  let B := ContinuousLinearMap.snd ℝ X (Covector V)
  have hpOpen := (open_cotangentProduct (V := V) U hU).mem_nhds hp
  have hz : z ∈ tangentProduct U V := localInverse_mapsTo U F hb hp
  have hzOpen := (open_tangentProduct (V := V) U hU).mem_nhds hz
  have hfD : DifferentiableAt ℝ F z := (hf.contDiffAt hzOpen).differentiableAt (by simp)
  have hI : ContDiffAt ℝ ∞ I p := (localInverse_smooth_on U F hU hf hb hnd).contDiffAt hpOpen
  have hvel : ContDiffAt ℝ ∞ vel p := by
    change ContDiffAt ℝ ∞ (Prod.snd ∘ I) p
    exact contDiffAt_snd.comp p hI
  have hV : HasFDerivAt vel DV p := (hvel.differentiableAt (by simp)).hasFDerivAt
  have hpv : (p.1, vel p) = z := Prod.ext (localInverse_base U F hb p).symm rfl
  have hF : HasFDerivAt F DF (p.1, vel p) := by
    rw [hpv]
    exact hfD.hasFDerivAt
  have hG : HasFDerivAt (fun q : X × Covector V => F (q.1,vel q))
      (DF.comp (A.prod DV)) p := by
    change HasFDerivAt (F ∘ fun q => (A q,vel q)) (DF.comp (A.prod DV)) p
    exact hF.comp p (A.hasFDerivAt.prodMk hV)
  have hP : HasFDerivAt (fun q : X × Covector V => q.2 (vel q))
      (p.2.comp DV + B.flip (vel p)) p :=
    B.hasFDerivAt.clm_apply hV
  have hForm : hamiltonianOn U F hb =ᶠ[𝓝 p]
      (fun q : X × Covector V => q.2 (vel q) - F (q.1,vel q)) := by
    filter_upwards [hpOpen] with q _hq
    have he : (q.1,vel q) = I q := Prod.ext (localInverse_base U F hb q).symm rfl
    change q.2 (vel q) - F (I q) = q.2 (vel q) - F (q.1,vel q)
    rw [he]
  have hm : momentum F z = p.2 := localInverse_fiber U F hb hp.1
  have hvelF := momentum_eq_total_restriction F z hfD
  have hposF := position_eq_total_restriction F z hfD
  have hcalc : p.2.comp DV + B.flip (vel p) - DF.comp (A.prod DV) =
      signedDifferential F z := by
    apply ContinuousLinearMap.ext
    intro u
    change p.2 (DV u) + u.2 (vel p) - DF (u.1,DV u) =
      u.2 z.2 - positionCovector F z u.1
    have hsplit : DF (u.1,DV u) = DF (u.1,0) + DF (0,DV u) := by
      rw [← map_add]
      simp
    have hx : positionCovector F z u.1 = DF (u.1,0) :=
      congrArg (fun g : Covector X => g u.1) hposF
    have hv : p.2 (DV u) = DF (0,DV u) :=
      congrArg (fun g : Covector V => g (DV u)) (hm.symm.trans hvelF)
    rw [hsplit, ← hx, ← hv]
    change p.2 (DV u) + u.2 z.2 - (positionCovector F z u.1 + p.2 (DV u)) =
      u.2 z.2 - positionCovector F z u.1
    ring
  have h := (hP.sub hG).congr_of_eventuallyEq hForm
  rw [hcalc] at h
  exact h

theorem local_hamiltonian_first_partials [CompleteSpace X] [CompleteSpace V]
    (U : Set X) (hU : IsOpen U) (F : X × V → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct U V))
    (hb : FibersBijective U F) (hnd : FibersRegular U F)
    {z : X × V} (hz : z ∈ tangentProduct U V) (a : X) (η : Covector V) :
    fderiv ℝ (hamiltonianOn U F hb) (legendre F z) (a,0) =
        -positionCovector F z a ∧
      fderiv ℝ (hamiltonianOn U F hb) (legendre F z) (0,η) = η z.2 := by
  have hp := legendre_mapsTo U F hz
  rw [(local_hamiltonian_hasFDerivAt U hU F hf hb hnd hp).fderiv,
    legendre_local_left_inv U F hb hz]
  simp [signedDifferential_apply]

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional actual native vector at the literal Legendre image. -/
theorem native_local_hamiltonian_vector_at_legendre
    (U : Set E) (hU : IsOpen U) (F : E × E → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct U E))
    (hb : FibersBijective U F) (hnd : FibersRegular U F)
    {z : E × E} (hz : z ∈ tangentProduct U E) :
    nativeHamiltonVector (fderiv ℝ (hamiltonianOn U F hb) (legendre F z)) =
      (z.2,positionCovector F z) := by
  apply contraction_injective
  intro w
  rw [nativeHamiltonVector_contracts,
    (local_hamiltonian_hasFDerivAt U hU F hf hb hnd (legendre_mapsTo U F hz)).fderiv,
    legendre_local_left_inv U F hb hz]
  rfl

/-- Actual Hamilton/EL equivalence at a time of the supplied clock.
No assumption is imposed on the Lagrangian off U or on the curve off S. -/
theorem actual_local_curve_hamilton_iff_euler_lagrange
    (U : Set E) (hU : IsOpen U) (F : E × E → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct U E))
    (hb : FibersBijective U F) (hnd : FibersRegular U F)
    (S : Set ℝ) (q v : ℝ → E) (t : ℝ) (hqU : q t ∈ U)
    (hq : HasDerivWithinAt q (v t) S t) :
    HasDerivWithinAt (fun s => legendre F (q s,v s))
      (nativeHamiltonVector (fderiv ℝ (hamiltonianOn U F hb) (legendre F (q t,v t)))) S t ↔
    HasDerivWithinAt (fun s => momentum F (q s,v s)) (positionCovector F (q t,v t)) S t := by
  have hz : (q t,v t) ∈ tangentProduct U E := ⟨hqU,trivial⟩
  rw [native_local_hamiltonian_vector_at_legendre U hU F hf hb hnd hz]
  constructor
  · intro h
    have hd := (ContinuousLinearMap.snd ℝ E (Covector E)).hasFDerivAt.comp_hasDerivWithinAt t h
    change HasDerivWithinAt
      (fun s => (ContinuousLinearMap.snd ℝ E (Covector E)) (legendre F (q s,v s)))
      ((ContinuousLinearMap.snd ℝ E (Covector E)) (v t,positionCovector F (q t,v t))) S t
    exact hd
  · intro h
    have hh : HasDerivWithinAt (fun s => (q s,momentum F (q s,v s)))
        (v t,positionCovector F (q t,v t)) S t :=
      HasFDerivAtFilter.prodMk hq h
    exact hh

/-- Literal equivalence along the supplied time set; only differentiability
within that set and configuration values in U there are used. -/
theorem actual_local_clock_hamilton_iff_euler_lagrange
    (U : Set E) (hU : IsOpen U) (F : E × E → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct U E))
    (hb : FibersBijective U F) (hnd : FibersRegular U F)
    (S : Set ℝ) (q : ℝ → E) (hqU : MapsTo q S U) (hq : DifferentiableOn ℝ q S) :
    (∀ t ∈ S, HasDerivWithinAt (fun s => legendre F (q s,derivWithin q S s))
      (nativeHamiltonVector (fderiv ℝ (hamiltonianOn U F hb)
        (legendre F (q t,derivWithin q S t)))) S t) ↔
    (∀ t ∈ S, HasDerivWithinAt (fun s => momentum F (q s,derivWithin q S s))
      (positionCovector F (q t,derivWithin q S t)) S t) := by
  constructor
  · intro h t ht
    exact (actual_local_curve_hamilton_iff_euler_lagrange U hU F hf hb hnd S q (derivWithin q S) t
      (hqU ht) ((hq t ht).hasDerivWithinAt)).mp (h t ht)
  · intro h t ht
    exact (actual_local_curve_hamilton_iff_euler_lagrange U hU F hf hb hnd S q (derivWithin q S) t
      (hqU ht) ((hq t ht).hasDerivWithinAt)).mpr (h t ht)

end Curve

#print axioms local_hamiltonian_hasFDerivAt
#print axioms local_hamiltonian_first_partials
#print axioms native_local_hamiltonian_vector_at_legendre
#print axioms actual_local_curve_hamilton_iff_euler_lagrange
#print axioms actual_local_clock_hamilton_iff_euler_lagrange

end CannasHarness.Chapter20ActualLocalHamiltonEulerLagrange
