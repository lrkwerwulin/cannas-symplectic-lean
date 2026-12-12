import CannasHarness.Chapter11HoferNativePeriodicMaximum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Native coordinate identities for Cartesian Laplacians and polar
jets of an actual real smooth function. No analytic mean-value
property, disk integration, or external PDE claim is imported. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel

def nativePolarPoint (s t r θ : ℝ) : P :=
  (s+r*Real.cos θ,t+r*Real.sin θ)

def nativePolarRadialJet (f : P→ℝ) (s t r θ : ℝ) : ℝ :=
  let z := nativePolarPoint s t r θ
  Real.cos θ * nativeCylinderPartial f domainS z +
    Real.sin θ * nativeCylinderPartial f domainT z

def nativePolarScaledAngularJet (f : P→ℝ) (s t r θ : ℝ) : ℝ :=
  let z := nativePolarPoint s t r θ
  (-Real.sin θ) * nativeCylinderPartial f domainS z +
    Real.cos θ * nativeCylinderPartial f domainT z

def nativePolarSecondRadialJet (f : P→ℝ) (s t r θ : ℝ) : ℝ :=
  let z := nativePolarPoint s t r θ
  let c := Real.cos θ
  let d := Real.sin θ
  c*(c*nativeCylinderPartial (nativeCylinderPartial f domainS) domainS z+
    d*nativeCylinderPartial (nativeCylinderPartial f domainS) domainT z)+
  d*(c*nativeCylinderPartial (nativeCylinderPartial f domainT) domainS z+
    d*nativeCylinderPartial (nativeCylinderPartial f domainT) domainT z)

def nativePolarAngularJetDerivative (f : P→ℝ) (s t r θ : ℝ) : ℝ :=
  let z := nativePolarPoint s t r θ
  let c := Real.cos θ
  let d := Real.sin θ
  r*((-d)*((-d)*nativeCylinderPartial (nativeCylinderPartial f domainS) domainS z+
    c*nativeCylinderPartial (nativeCylinderPartial f domainS) domainT z)+
    c*((-d)*nativeCylinderPartial (nativeCylinderPartial f domainT) domainS z+
      c*nativeCylinderPartial (nativeCylinderPartial f domainT) domainT z))-
    nativePolarRadialJet f s t r θ

theorem native_fderiv_pair_eq_weighted_partials (f : P→ℝ) (z : P) (x y : ℝ) :
    fderiv ℝ f z (x,y)=x*nativeCylinderPartial f domainS z+y*nativeCylinderPartial f domainT z := by
  have h : (x,y)=(x • domainS + y • domainT : P) := by
    ext <;> simp [domainS,domainT]
  conv_lhs => rw [h]
  simp [nativeCylinderPartial,smul_eq_mul]

theorem nativePolarPoint_snd_mem (s t r θ : ℝ) (h : |r|<s) :
    nativePolarPoint s t r θ∈hoferOpenHalfPlane := by
  have hAbs : |r*Real.cos θ|≤|r| := by
    rw [abs_mul]
    calc _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩) (abs_nonneg _)
         _=_:=mul_one _
  refine ⟨?_,mem_univ _⟩
  change 0<s+r*Real.cos θ
  linarith [neg_abs_le (r*Real.cos θ)]

/-- The derivative of the original f along a radial line. -/
theorem native_polar_radial_hasDerivAt
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t r θ : ℝ) (hr : |r|<s) :
    HasDerivAt (fun q : ℝ=>f (nativePolarPoint s t q θ)) (nativePolarRadialJet f s t r θ) r := by
  let z := nativePolarPoint s t r θ
  have hz : z∈hoferOpenHalfPlane := nativePolarPoint_snd_mem s t r θ hr
  have hg : HasDerivAt (fun q : ℝ=>nativePolarPoint s t q θ) (Real.cos θ,Real.sin θ) r := by
    have hI := hasDerivAt_id r
    simpa only [nativePolarPoint,one_mul,id_eq] using
      ((hI.mul_const (Real.cos θ)).const_add s).prodMk ((hI.mul_const (Real.sin θ)).const_add t)
  have hd := ((hf z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt r hg
  rw [native_fderiv_pair_eq_weighted_partials] at h
  exact h

/-- The derivative in the true angle coordinate, with the correct
radius multiplier on the pair of angular tangent coefficients. -/
theorem native_polar_angular_hasDerivAt
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t r θ : ℝ) (hr : |r|<s) :
    HasDerivAt (fun φ : ℝ=>f (nativePolarPoint s t r φ)) (r*nativePolarScaledAngularJet f s t r θ) θ := by
  let z := nativePolarPoint s t r θ
  have hz : z∈hoferOpenHalfPlane := nativePolarPoint_snd_mem s t r θ hr
  have hg : HasDerivAt (fun φ : ℝ=>nativePolarPoint s t r φ) (r*(-Real.sin θ),r*Real.cos θ) θ := by
    exact (((Real.hasDerivAt_cos θ).const_mul r).const_add s).prodMk
      (((Real.hasDerivAt_sin θ).const_mul r).const_add t)
  have hd := ((hf z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt θ hg
  rw [native_fderiv_pair_eq_weighted_partials] at h
  have he : r*nativePolarScaledAngularJet f s t r θ=
      (r*(-Real.sin θ))*nativeCylinderPartial f domainS z+
      (r*Real.cos θ)*nativeCylinderPartial f domainT z := by
    unfold nativePolarScaledAngularJet
    dsimp [z]
    ring
  rw [he]
  exact h

theorem native_polar_radialJet_hasDerivAt
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t r θ : ℝ) (hr : |r|<s) :
    HasDerivAt (fun q : ℝ=>nativePolarRadialJet f s t q θ) (nativePolarSecondRadialJet f s t r θ) r := by
  have hS := native_polar_radial_hasDerivAt (nativeCylinderPartial f domainS)
    (nativeCylinderPartial_smoothOn_halfPlane f hf _) s t r θ hr
  have hT := native_polar_radial_hasDerivAt (nativeCylinderPartial f domainT)
    (nativeCylinderPartial_smoothOn_halfPlane f hf _) s t r θ hr
  exact (hS.const_mul (Real.cos θ)).add (hT.const_mul (Real.sin θ))

theorem native_polar_scaledAngularJet_hasDerivAt
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t r θ : ℝ) (hr : |r|<s) :
    HasDerivAt (fun φ : ℝ=>nativePolarScaledAngularJet f s t r φ) (nativePolarAngularJetDerivative f s t r θ) θ := by
  have hS := native_polar_angular_hasDerivAt (nativeCylinderPartial f domainS)
    (nativeCylinderPartial_smoothOn_halfPlane f hf _) s t r θ hr
  have hT := native_polar_angular_hasDerivAt (nativeCylinderPartial f domainT)
    (nativeCylinderPartial_smoothOn_halfPlane f hf _) s t r θ hr
  have h := ((Real.hasDerivAt_sin θ).neg.mul hS).add ((Real.hasDerivAt_cos θ).mul hT)
  have he : nativePolarAngularJetDerivative f s t r θ =
      (-Real.cos θ)*nativeCylinderPartial f domainS (nativePolarPoint s t r θ)+
        (-Real.sin θ)*(r*nativePolarScaledAngularJet (nativeCylinderPartial f domainS) s t r θ)+
      ((-Real.sin θ)*nativeCylinderPartial f domainT (nativePolarPoint s t r θ)+
        Real.cos θ*(r*nativePolarScaledAngularJet (nativeCylinderPartial f domainT) s t r θ)) := by
    simp only [nativePolarAngularJetDerivative,nativePolarScaledAngularJet,nativePolarRadialJet]
    ring
  rw [he]
  exact h

theorem native_polar_exact_weighted_laplacian
    (f : P→ℝ) (s t r θ : ℝ) :
    r*nativePolarSecondRadialJet f s t r θ+nativePolarRadialJet f s t r θ+
        nativePolarAngularJetDerivative f s t r θ =
      r*nativeCylinderLaplacian f (nativePolarPoint s t r θ) := by
  let z := nativePolarPoint s t r θ
  simp only [nativePolarAngularJetDerivative,nativePolarSecondRadialJet,nativeCylinderLaplacian]
  linear_combination r * (nativeCylinderPartial (nativeCylinderPartial f domainS) domainS z+
    nativeCylinderPartial (nativeCylinderPartial f domainT) domainT z) * (Real.sin_sq_add_cos_sq θ)

theorem native_polar_scaledAngularJet_closed
    (f : P→ℝ) (s t r : ℝ) :
    nativePolarScaledAngularJet f s t r Real.pi =
      nativePolarScaledAngularJet f s t r (-Real.pi) := by
  simp [nativePolarScaledAngularJet,nativePolarPoint,Real.sin_neg,Real.cos_neg]

#print axioms native_polar_radialJet_hasDerivAt
#print axioms native_polar_scaledAngularJet_hasDerivAt
#print axioms native_polar_exact_weighted_laplacian
end CannasHarness.Smooth.Ch11HoferEnergy
