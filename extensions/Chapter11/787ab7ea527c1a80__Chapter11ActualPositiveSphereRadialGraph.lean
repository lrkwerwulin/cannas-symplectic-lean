import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! Genuine star-shaped graphs of arbitrary positive smooth radial
functions on the actual Mathlib sphere. The actual smooth embeddings,
their compact images and the original radial transversality are proved.
No radial graph, immersion, or tangent-space formula is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Metric Topology Function Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace CannasHarness.Smooth.Ch11ActualPositiveSphereRadialGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "S" => Metric.sphere (0:H) 1

def actualWeinsteinSphereRadialGraph (r : S→ℝ) (p : S) : H := r p • p.val

omit [InnerProductSpace ℝ H] in
@[simp] theorem actual_weinstein_sphere_norm (p : S) : ‖p.val‖=1 :=
  mem_sphere_zero_iff_norm.mp p.property

theorem actual_weinstein_radial_graph_norm (r : S→ℝ) (hr : ∀p,0<r p) (p : S) :
    ‖actualWeinsteinSphereRadialGraph r p‖=r p := by
  rw [actualWeinsteinSphereRadialGraph,norm_smul,Real.norm_eq_abs,abs_of_pos (hr p),
    actual_weinstein_sphere_norm,mul_one]

theorem actual_weinstein_radial_graph_injective (r : S→ℝ) (hr : ∀p,0<r p) :
    Injective (actualWeinsteinSphereRadialGraph r) := by
  intro p q h
  have hd := congrArg norm h
  rw [actual_weinstein_radial_graph_norm r hr,actual_weinstein_radial_graph_norm r hr] at hd
  apply Subtype.ext
  change r p • p.val=r q • q.val at h
  rw [←hd] at h
  have e := congrArg (fun y : H=>(r p)⁻¹ • y) h
  simpa only [smul_smul,inv_mul_cancel₀ (hr p).ne',one_smul] using e

theorem actual_weinstein_radial_graph_unique_positive_ray (r : S→ℝ) (hr : ∀p,0<r p) (p : S) :
    ∃! t : ℝ,0<t ∧ t • p.val∈range (actualWeinsteinSphereRadialGraph r) := by
  refine ⟨r p,⟨hr p,⟨p,rfl⟩⟩,?_⟩
  rintro s ⟨hs,⟨q,hq⟩⟩
  have hh := congrArg norm hq
  rw [actual_weinstein_radial_graph_norm r hr,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    actual_weinstein_sphere_norm,mul_one] at hh
  have hqp : q.val=p.val := by
    change r q • q.val=s • p.val at hq
    rw [←hh] at hq
    simpa only [smul_smul,inv_mul_cancel₀ (hr q).ne',one_smul] using
      congrArg (fun y : H=>(r q)⁻¹ • y) hq
  exact hh.symm.trans (congrArg r (Subtype.ext hqp))

variable {n : ℕ} [Fact (Module.finrank ℝ H=n+1)]
local notation "V" => (EuclideanSpace ℝ (Fin n))
local notation "IV" => 𝓘(ℝ,V)
local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_weinstein_radial_graph_smooth (r : S→ℝ) (hr : ContMDiff IV IR ∞ r) :
    ContMDiff IV IH ∞ (actualWeinsteinSphereRadialGraph r) :=
  hr.smul (contMDiff_coe_sphere (n:=n))

theorem actual_weinstein_radial_graph_compact (r : S→ℝ)
    (hr : ContMDiff IV IR ∞ r) (hp : ∀p,0<r p) :
    IsCompact (range (actualWeinsteinSphereRadialGraph r)) ∧
    IsClosedEmbedding (actualWeinsteinSphereRadialGraph r) := by
  have he : Module.finrank ℝ H=n+1 := Fact.out
  have hDim : 0<Module.finrank ℝ H := by omega
  letI : FiniteDimensional ℝ H := FiniteDimensional.of_finrank_pos hDim
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc := (actual_weinstein_radial_graph_smooth r hr).continuous
  exact ⟨isCompact_range hc,hc.isClosedEmbedding (actual_weinstein_radial_graph_injective r hp)⟩

def actualWeinsteinSpherePush (p : S) : V→L[ℝ]H :=
  mfderiv IV IH (fun q : S=>q.val) p

def actualWeinsteinRadialPush (r : S→ℝ) (p : S) : V→L[ℝ]H :=
  mfderiv IV IH (actualWeinsteinSphereRadialGraph r) p

theorem actual_weinstein_sphere_push_orthogonal (p : S) (u : V) :
    inner ℝ p.val (actualWeinsteinSpherePush (n:=n) p u)=0 := by
  have hu : actualWeinsteinSpherePush (n:=n) p u ∈ (ℝ ∙ (p.val:H))ᗮ := by
    rw [←range_mfderiv_coe_sphere (n:=n) p]
    exact ⟨u,rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu

def actualWeinsteinRadiusDifferential (r : S→ℝ) (p : S) : V→L[ℝ]ℝ :=
  mfderiv IV IR r p

theorem actual_weinstein_radial_push_formula (r : S→ℝ) (hr : ContMDiff IV IR ∞ r)
    (p : S) (u : V) :
    actualWeinsteinRadialPush (n:=n) r p u =
      r p • actualWeinsteinSpherePush (n:=n) p u + (actualWeinsteinRadiusDifferential (n:=n) r p u) • p.val := by
  let b : S→H := Subtype.val
  have hi : ContMDiff IV IH ∞ b := contMDiff_coe_sphere (n:=n)
  have h := mvfderiv_smul (hr.mdifferentiableAt (x:=p) (by simp))
    (hi.mdifferentiableAt (x:=p) (by simp))
  let J := actualWeinsteinRadiusDifferential (n:=n) r p
  have he := congrArg (fun D : V→L[ℝ]H=>D u) h
  change actualWeinsteinRadialPush (n:=n) r p u =
    r p • actualWeinsteinSpherePush (n:=n) p u + (J u) • p.val
  exact he

theorem actual_weinstein_radial_push_nonparallel (r : S→ℝ) (hr : ContMDiff IV IR ∞ r)
    (hp : ∀p,0<r p) (p : S) (u : V) (s : ℝ)
    (h : actualWeinsteinRadialPush (n:=n) r p u=s • p.val) : u=0 := by
  let D := actualWeinsteinSpherePush (n:=n) p
  let a : ℝ := actualWeinsteinRadiusDifferential (n:=n) r p u
  have hF := actual_weinstein_radial_push_formula r hr p u
  change actualWeinsteinRadialPush (n:=n) r p u=r p • D u+a•p.val at hF
  have he := hF.symm.trans h
  have hI := congrArg (fun x : H=>inner ℝ p.val x) he
  have hr0 : inner ℝ p.val (D u)=0 := actual_weinstein_sphere_push_orthogonal p u
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,hr0,
    mul_zero,zero_add,real_inner_self_eq_norm_sq,actual_weinstein_sphere_norm,one_pow,
    mul_one,mul_one] at hI
  rw [hI] at he
  have hZero : r p • D u=0 := add_right_cancel (he.trans (zero_add (s • p.val)).symm)
  have hZ : D u=0 := (smul_eq_zero.mp hZero).resolve_left (hp p).ne'
  exact (mfderiv_coe_sphere_injective (n:=n) p) (hZ.trans D.map_zero.symm)

theorem actual_weinstein_radial_push_injective (r : S→ℝ) (hr : ContMDiff IV IR ∞ r)
    (hp : ∀p,0<r p) (p : S) : Injective (actualWeinsteinRadialPush (n:=n) r p) := by
  intro u v h
  apply sub_eq_zero.mp
  apply actual_weinstein_radial_push_nonparallel r hr hp p (u-v) 0
  rw [map_sub,h,sub_self,zero_smul]

theorem actual_weinstein_radial_transverse (r : S→ℝ) (hr : ContMDiff IV IR ∞ r)
    (hp : ∀p,0<r p) (p : S) :
    (1/2:ℝ) • actualWeinsteinSphereRadialGraph r p∉
      LinearMap.range (actualWeinsteinRadialPush (n:=n) r p).toLinearMap := by
  rintro ⟨u,hu⟩
  have he : actualWeinsteinRadialPush (n:=n) r p u=((1/2:ℝ)*r p) • p.val := by
    change actualWeinsteinRadialPush (n:=n) r p u=(1/2:ℝ) • (r p • p.val) at hu
    simpa only [smul_smul] using hu
  have h := actual_weinstein_radial_push_nonparallel r hr hp p u _ he
  rw [h,map_zero] at he
  have hq := (smul_eq_zero.mp he.symm).resolve_right (ne_zero_of_mem_unit_sphere p)
  exact (mul_ne_zero (by norm_num) (hp p).ne') hq

#print axioms actual_weinstein_radial_graph_unique_positive_ray
#print axioms actual_weinstein_radial_graph_compact
#print axioms actual_weinstein_radial_push_injective
#print axioms actual_weinstein_radial_transverse
end CannasHarness.Smooth.Ch11ActualPositiveSphereRadialGraph

