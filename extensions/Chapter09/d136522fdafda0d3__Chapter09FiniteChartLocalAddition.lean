import CannasHarness.Chapter09ChartShiftZeroDerivative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09FiniteChartLocalAddition
open Ch09NativeChartShift Ch09ChartShiftZeroDerivative
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.tangent IE

structure Data where
  center : M
  weight : M→ℝ
  smooth : ContMDiff IE IR ∞ weight
  subordinate : tsupport weight⊆(chartAt E center).source

def compose : List (Data (E := E) (M := M))→TangentBundle IE M→M
  | [],u=>u.proj
  | a::L,u=>shift a.center a.weight (u,compose L u)

def valid : List (Data (E := E) (M := M))→Set (TangentBundle IE M)
  | []=>univ
  | a::L=>valid L ∩ (fun u=>(u,compose L u)) ⁻¹' domain a.center a.weight

def weightSum (L : List (Data (E := E) (M := M))) (p : M) : ℝ :=
  (L.map (fun a=>a.weight p)).sum

theorem compose_zero (L : List (Data (E := E) (M := M))) (p : M) :
    compose L (⟨p,0⟩ : TangentBundle IE M)=p := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [compose,ih,shift_zero]

theorem valid_zero (L : List (Data (E := E) (M := M))) (p : M) :
    (⟨p,0⟩ : TangentBundle IE M)∈valid L := by
  induction L with
  | nil => exact mem_univ _
  | cons a L ih =>
    refine ⟨ih,?_⟩
    change ((⟨p,0⟩ : TangentBundle IE M),compose L ⟨p,0⟩)∈domain a.center a.weight
    rw [compose_zero]
    exact zero_diagonal_mem_domain a.center a.weight a.subordinate p

/-- The finite composed map is native smooth on a genuine open domain
containing the entire zero section. Domain membership of every
intermediate chart translation is actually enforced. -/
theorem compose_open_and_smooth (L : List (Data (E := E) (M := M))) :
    IsOpen (valid L) ∧ ContMDiffOn IT IE ∞ (compose L) (valid L) := by
  induction L with
  | nil =>
    exact ⟨isOpen_univ,(Bundle.contMDiff_proj (IB := IE) (n := ∞) (TangentSpace IE)).contMDiffOn⟩
  | cons a L ih =>
    have hpair : ContMDiffOn IT ((IT).prod IE) ∞
        (fun u : TangentBundle IE M=>(u,compose L u)) (valid L) :=
      contMDiffOn_id.prodMk ih.2
    have hopen : IsOpen (valid (a::L)) :=
      hpair.continuousOn.isOpen_inter_preimage ih.1
        (domain_open a.center a.weight a.smooth a.subordinate)
    have hsmooth : ContMDiffOn IT IE ∞ (compose (a::L)) (valid (a::L)) :=
      (shift_smoothOn a.center a.weight a.smooth a.subordinate).comp
        (hpair.mono inter_subset_left) (fun _ hu=>hu.2)
    exact ⟨hopen,hsmooth⟩

/-- The actual vertical derivative adds the individual cutoff weights.
The proof composes the true joint derivatives at the zero section,
rather than postulating a local-addition derivative identity. -/
theorem compose_vertical_hasMFDerivAt (L : List (Data (E := E) (M := M))) (p : M) :
    HasMFDerivAt IE IE (fun v : E=>compose L (⟨p,v⟩ : TangentBundle IE M)) 0
      (weightSum L p • ContinuousLinearMap.id ℝ E) := by
  induction L with
  | nil =>
    simpa only [compose,weightSum,List.map_nil,List.sum_nil,zero_smul] using
      (hasMFDerivAt_const p (0:E))
  | cons a L ih =>
    have hj : HasMFDerivAt IE ((IE).prod IE)
        (fun v : E=>(v,compose L (⟨p,v⟩ : TangentBundle IE M))) 0
        ((ContinuousLinearMap.id ℝ E).prod
          (weightSum L p • ContinuousLinearMap.id ℝ E)) :=
      (hasMFDerivAt_id (0:E)).prodMk ih
    have hg : HasMFDerivAt ((IE).prod IE) IE
        (fun z : E×M=>shift a.center a.weight ((⟨p,z.1⟩ : TangentBundle IE M),z.2))
        (0,compose L (⟨p,0⟩ : TangentBundle IE M))
        (a.weight p • ContinuousLinearMap.fst ℝ E E+ContinuousLinearMap.snd ℝ E E) := by
      rw [compose_zero]
      exact shift_zero_joint_hasMFDerivAt a.center a.weight a.subordinate p
    have hh := hg.comp 0 hj
    have hder :
        (a.weight p • ContinuousLinearMap.fst ℝ E E+ContinuousLinearMap.snd ℝ E E).comp
          ((ContinuousLinearMap.id ℝ E).prod
            (weightSum L p • ContinuousLinearMap.id ℝ E))=
          weightSum (a::L) p • ContinuousLinearMap.id ℝ E := by
      apply ContinuousLinearMap.ext
      intro v
      change a.weight p • v+weightSum L p • v=weightSum (a::L) p • v
      simp only [weightSum,List.map_cons,List.sum_cons,add_smul]
    exact hh.congr_mfderiv hder

/-- A finite actual chart partition whose weights add to one at p has
the required native identity vertical derivative there. -/
theorem compose_vertical_identity (L : List (Data (E := E) (M := M))) (p : M)
    (hp : weightSum L p=1) :
    HasMFDerivAt IE IE (fun v : E=>compose L (⟨p,v⟩ : TangentBundle IE M)) 0
      (ContinuousLinearMap.id ℝ E) := by
  have h := compose_vertical_hasMFDerivAt L p
  rwa [hp,one_smul] at h

#print axioms compose_zero
#print axioms valid_zero
#print axioms compose_open_and_smooth
#print axioms compose_vertical_hasMFDerivAt
#print axioms compose_vertical_identity
end CannasHarness.Smooth.Ch09FiniteChartLocalAddition
