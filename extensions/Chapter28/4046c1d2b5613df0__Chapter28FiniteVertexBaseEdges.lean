import CannasHarness.Chapter28FiniteVertexRadialCone

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28FiniteVertexBaseEdges
open CannasHarness.Chapter28FiniteVertexConeBase
open CannasHarness.Chapter28FiniteVertexRadialCone
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (vertices : Set V) (p : V) (A : ActualFiniteVertexSupport vertices p)
local notation "P" => convexHull ℝ vertices
local notation "B" => actualFiniteVertexConeBase vertices p A
local notation "normV" => actualNormalizeVertexDirection vertices p A

theorem actualFiniteVertex_height_nonneg (x : V) (hx : x∈P) : 0≤A.height (x-p) := by
  by_cases he : x=p
  · subst x
    simp
  · exact (actualFiniteVertexDirectionCone_normalize vertices p A x hx he).1.le

theorem actualFiniteVertex_normalize_recover (x : V) (hx : x∈P) (hxp : x≠p) :
    A.height (x-p)•normV x=x-p := by
  have ht := (actualFiniteVertexDirectionCone_normalize vertices p A x hx hxp).1
  change A.height (x-p)•((A.height (x-p))⁻¹•(x-p))=x-p
  rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]

/-- The WHOLE original ray face,not an assumed edge or merely a short
segment:the equation is in the unchanged ambient vector space. -/
def actualVertexBaseRayFace (b : V) : Set V :=
  {x∈P | x-p=A.height (x-p)•b}
local notation "F" => actualVertexBaseRayFace vertices p A

theorem actualVertexBaseRayFace_extreme (b : V) (hb : b∈(B).extremePoints ℝ) :
    IsExtreme ℝ P (F b) := by
  refine ⟨fun x hx↦hx.1,?_⟩
  intro x hx y hy z hz hSeg
  obtain ⟨a,c,ha,hc,hac,hEq⟩ := hSeg
  refine ⟨hx,?_⟩
  by_cases hxp : x=p
  · subst x
    simp
  have hX := actualFiniteVertexDirectionCone_normalize vertices p A x hx hxp
  have hAffine : z-p=a•(x-p)+c•(y-p) := by
    rw [←hEq]
    calc
      _ = a•x+c•y-(a+c)•p := by rw [hac,one_smul]
      _ = a•(x-p)+c•(y-p) := by module
  by_cases hyp : y=p
  · subst y
    have hVec : z-p=a•(x-p) := by simpa only [sub_self,smul_zero,add_zero] using hAffine
    have hHeight : A.height (z-p)=a*A.height (x-p) := by rw [hVec,map_smul];rfl
    have h := hz.2
    rw [hHeight,hVec,mul_smul] at h
    have h' := congrArg (fun w : V↦a⁻¹•w) h
    simpa only [smul_smul,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul,one_smul] using h'
  have hY := actualFiniteVertexDirectionCone_normalize vertices p A y hy hyp
  have hHeight : A.height (z-p)=a*A.height (x-p)+c*A.height (y-p) := by
    rw [hAffine,map_add,map_smul,map_smul]
    rfl
  have hZ : 0<A.height (z-p) := by
    rw [hHeight]
    exact add_pos (mul_pos ha hX.1) (mul_pos hc hY.1)
  have hOpen : b∈openSegment ℝ (normV x) (normV y) := by
    refine ⟨a*A.height (x-p)/A.height (z-p),c*A.height (y-p)/A.height (z-p),
      div_pos (mul_pos ha hX.1) hZ,div_pos (mul_pos hc hY.1) hZ,?_,?_⟩
    · rw [←add_div,←hHeight]
      exact div_self hZ.ne'
    · have hxN : (a*A.height (x-p)/A.height (z-p))•normV x=
          (A.height (z-p))⁻¹•(a•(x-p)) := by
        change (a*A.height (x-p)/A.height (z-p))•((A.height (x-p))⁻¹•(x-p))=_
        rw [smul_smul,smul_smul]
        congr 1
        rw [div_eq_mul_inv]
        calc
          _ = (A.height (z-p))⁻¹*a*(A.height (x-p)*(A.height (x-p))⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hX.1.ne',mul_one]
      have hyN : (c*A.height (y-p)/A.height (z-p))•normV y=
          (A.height (z-p))⁻¹•(c•(y-p)) := by
        change (c*A.height (y-p)/A.height (z-p))•((A.height (y-p))⁻¹•(y-p))=_
        rw [smul_smul,smul_smul]
        congr 1
        rw [div_eq_mul_inv]
        calc
          _ = (A.height (z-p))⁻¹*c*(A.height (y-p)*(A.height (y-p))⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hY.1.ne',mul_one]
      rw [hxN,hyN,←smul_add,←hAffine]
      calc
        (A.height (z-p))⁻¹•(z-p)=(A.height (z-p))⁻¹•(A.height (z-p)•b) :=
          congrArg (fun w : V↦(A.height (z-p))⁻¹•w) hz.2
        _ = b := by rw [smul_smul,inv_mul_cancel₀ hZ.ne',one_smul]
  have hNorm : normV x=b := hb.2 hX.2 hY.2 hOpen
  rw [←hNorm]
  exact (actualFiniteVertex_normalize_recover vertices p A x hx hxp).symm

theorem actualVertexBaseRayFace_base (hp : p∈P) (b : V) : p∈F b := by
  exact ⟨hp,by simp⟩

theorem actualVertexBaseRayFace_hit (b : V) (hb : b∈B) (t : ℝ)
    (hHit : p+t•b∈P) : p+t•b∈F b := by
  refine ⟨hHit,?_⟩
  have hB := actualFiniteVertexConeBase_height vertices p A b hb
  rw [add_sub_cancel_left,map_smul,hB,smul_eq_mul,mul_one]

theorem actualVertexBaseRayFace_compact (hV : vertices.Finite) (b : V) : IsCompact (F b) := by
  have hClosed : IsClosed {x : V | x-p=A.height (x-p)•b} :=
    isClosed_eq (continuous_id.sub continuous_const)
      ((A.height.continuous.comp (continuous_id.sub continuous_const)).smul continuous_const)
  exact (hV.isCompact_convexHull ℝ).inter_right hClosed

/-- Every ACTUAL extreme point of the compact direction base produces
an ACTUAL whole nondegenerate extreme segment face of the ORIGINAL
finite-V polytope. No edge-cone or facet witness is input. -/
theorem actualFiniteVertexBase_extreme_gives_original_edge (hV : vertices.Finite)
    (hp : p∈P) (b : V) (hb : b∈(B).extremePoints ℝ) :
    ∃s : ℝ,0<s ∧ p+s•b∈P ∧
      F b=segment ℝ p (p+s•b) ∧ p≠p+s•b ∧ IsExtreme ℝ P (segment ℝ p (p+s•b)) := by
  let coord : V→ℝ := fun x↦A.height (x-p)
  have hCoord : Continuous coord := A.height.continuous.comp (continuous_id.sub continuous_const)
  have hpF := actualVertexBaseRayFace_base vertices p A hp b
  have hCompact := actualVertexBaseRayFace_compact vertices p A hV b
  obtain ⟨s,hs⟩ := (hCompact.image hCoord).exists_isGreatest ⟨coord p,⟨p,hpF,rfl⟩⟩
  obtain ⟨q,hqF,hqs⟩ := hs.1
  change A.height (q-p)=s at hqs
  have hq : q=p+s•b := by
    calc
      q = p+(q-p) := by abel
      _ = p+s•b := by rw [hqF.2,hqs]
  have hB := actualFiniteVertexConeBase_height vertices p A b hb.1
  obtain ⟨t,ht,hHit⟩ := actualFiniteVertexConeBase_radial vertices p A hp b hb.1
  have hHitF := actualVertexBaseRayFace_hit vertices p A b hb.1 t hHit
  have hCoordT : coord (p+t•b)=t := by
    change A.height (p+t•b-p)=t
    rw [add_sub_cancel_left,map_smul,hB,smul_eq_mul,mul_one]
  have hTS := hs.2 (show coord (p+t•b)∈coord '' F b from ⟨_,hHitF,rfl⟩)
  rw [hCoordT] at hTS
  have hS : 0<s := ht.trans_le hTS
  have hEndP : p+s•b∈P := hq ▸ hqF.1
  have hFace : F b=segment ℝ p (p+s•b) := by
    apply Set.Subset.antisymm
    · intro x hx
      have h0 := actualFiniteVertex_height_nonneg vertices p A x hx.1
      have hMax := hs.2 (show coord x∈coord '' F b from ⟨x,hx,rfl⟩)
      rw [segment_eq_image']
      refine ⟨coord x/s,⟨div_nonneg h0 hS.le,(div_le_one hS).mpr hMax⟩,?_⟩
      change p+(coord x/s)•(p+s•b-p)=x
      rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hS.ne']
      change p+A.height (x-p)•b=x
      rw [←hx.2]
      abel
    · intro x hx
      have hxP := (convex_convexHull ℝ vertices).segment_subset hp hEndP hx
      rw [segment_eq_image'] at hx
      obtain ⟨r,hr,rfl⟩ := hx
      refine ⟨hxP,?_⟩
      simp only [add_sub_cancel_left,map_smul,hB,smul_eq_mul,mul_one,mul_smul]
  have hNe : p≠p+s•b := by
    intro he
    have h := congrArg (fun x : V↦A.height (x-p)) he
    have hs0 : s=0 := by
      simpa only [sub_self,map_zero,add_sub_cancel_left,map_smul,hB,smul_eq_mul,mul_one] using h.symm
    exact hS.ne' hs0
  refine ⟨s,hS,hEndP,hFace,hNe,?_⟩
  rw [←hFace]
  exact actualVertexBaseRayFace_extreme vertices p A b hb

end CannasHarness.Chapter28FiniteVertexBaseEdges
