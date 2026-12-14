import CannasHarness.Chapter11HoferNativePlanarCompactMaximum

/-! A genuine translated Euclidean tangent annulus in the native
Cartesian plane. Prove, rather than postulate, the nonsingular log
barrier on the entire annulus and compare its inward normal slope. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "Q" => nativeHoferRadiusSq
local notation "l" => nativeCylinderPartial

def nativeHoferTangentDiskCenter (z : P) (R : ℝ) : P := (z.1-R,z.2)
def nativeHoferTrueInnerRing (z : P) (R ℓ : ℝ) : Set P :=
  {x|Q (x-nativeHoferTangentDiskCenter z R)=ℓ^2}

def nativeHoferRoundLogWidth (R ℓ : ℝ) : ℝ := Real.log (R^2)-Real.log (ℓ^2)

def nativeHoferRoundLogBarrier (c : P) (R ℓ m : ℝ) (x : P) : ℝ :=
  (m/nativeHoferRoundLogWidth R ℓ)*(Real.log (R^2)-Real.log (Q (x-c)))

theorem native_hofer_round_log_width_pos (R ℓ : ℝ) (hℓ : 0<ℓ) (hℓR : ℓ<R) :
    0<nativeHoferRoundLogWidth R ℓ := by
  apply sub_pos.mpr
  apply Real.log_lt_log (sq_pos_of_pos hℓ)
  exact (sq_lt_sq₀ hℓ.le (hℓ.trans hℓR).le).mpr hℓR

private theorem native_hofer_translated_log_sq_derivative (c z : P) (hz : 0<Q (z-c)) :
    HasFDerivAt (fun w=>Real.log (Q (w-c)))
      ((Q (z-c))⁻¹ • ((2*(z.1-c.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ+
        (2*(z.2-c.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have hLog : HasDerivAt Real.log (Q (z-c))⁻¹ (Q (z-c)) := Real.hasDerivAt_log hz.ne'
  exact hLog.comp_hasFDerivAt z (native_hofer_translated_radius_sq_hasFDerivAt c z)

theorem native_hofer_translated_log_sq_laplacian_zero (c z : P) (hz : 0<Q (z-c)) :
    nativeCylinderLaplacian (fun w=>Real.log (Q (w-c))) z=0 := by
  let f := fun w=>Real.log (Q (w-c))
  let q := fun w=>Q (w-c)
  let Z := {w : P|0<q w}
  have hZ : IsOpen Z := isOpen_lt continuous_const ((native_hofer_translated_radius_sq_smooth c).continuous)
  have hP (v : P) (e : P→ℝ) (he : e=Prod.fst ∧ v=domainS ∨ e=Prod.snd ∧ v=domainT) :
      l (l f v) v z=(2*q z-(2*(e z-e c))^2)/(q z)^2 := by
    have hF (y : P) (hy : y∈Z) : l f v y=2*(e y-e c)/q y := by
      have hd := (native_hofer_translated_log_sq_derivative c y hy).fderiv
      unfold nativeCylinderPartial
      change fderiv ℝ f y v=_
      rw [hd]
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [q,domainS,domainT,smul_eq_mul,div_eq_mul_inv,mul_comm]
    have hEv : l f v=ᶠ[𝓝 z] fun y=>2*(e y-e c)/q y :=
      mem_of_superset (hZ.mem_nhds hz) (fun y hy=>hF y hy)
    let A : P→L[ℝ]ℝ := (2*(z.1-c.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ+
      (2*(z.2-c.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hA : A v=2*(e z-e c) := by
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [A,domainS,domainT,smul_eq_mul]
    obtain ⟨B,hB,hV⟩ : ∃ B : P→L[ℝ]ℝ,
        HasFDerivAt (fun y=>2*(e y-e c)) B z ∧ B v=2 := by
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · refine ⟨(2:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ,
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub_const c.1).const_mul 2,?_⟩
        norm_num [domainS,smul_eq_mul]
      · refine ⟨(2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ,
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub_const c.2).const_mul 2,?_⟩
        norm_num [domainT,smul_eq_mul]
    have hq : HasFDerivAt q A z := native_hofer_translated_radius_sq_hasFDerivAt c z
    have hI : HasDerivAt (fun v : ℝ=>v⁻¹) (-(q z ^ 2)⁻¹) (q z) := hasDerivAt_inv hz.ne'
    have hMul := (hB.mul (hI.comp_hasFDerivAt z hq)).fderiv
    change fderiv ℝ (fun y=>2*(e y-e c)*(q y)⁻¹) z=
      (2*(e z-e c)) • (-(q z ^ 2)⁻¹ • A)+(q z)⁻¹ • B at hMul
    have e' : (fun y=>2*(e y-e c)/q y)=(fun y=>2*(e y-e c)*(q y)⁻¹) :=
      funext (fun _=>div_eq_mul_inv _ _)
    change fderiv ℝ (l f v) z v=_
    rw [hEv.fderiv_eq,e',hMul]
    simp only [add_apply,smul_apply,smul_eq_mul,hA,hV]
    rw [div_eq_mul_inv]
    field_simp [show q z≠0 from hz.ne']
    ring
  change l (l f domainS) domainS z+l (l f domainT) domainT z=0
  rw [hP domainS Prod.fst (Or.inl ⟨rfl,rfl⟩),hP domainT Prod.snd (Or.inr ⟨rfl,rfl⟩),←add_div]
  apply div_eq_zero_iff.mpr
  left
  dsimp [q,nativeHoferRadiusSq]
  ring

theorem native_hofer_true_tangent_disk_geometry (z : P) (hz : z.1=0) {R ℓ : ℝ}
    (hℓ : 0<ℓ) (hℓR : ℓ<R) :
    let c := nativeHoferTangentDiskCenter z R
    (∀ x : P,Q (x-c)≤R^2→x∈nativeHoferCRClosedLeft) ∧
    (∀ x : P,Q (x-c)<R^2→x∈nativeHoferCROpenLeft) ∧
    z∈{x : P|Q (x-c)=R^2} ∧
    (∀ t∈Ioo (0:ℝ) (R-ℓ),ℓ^2≤Q ((z-t • domainS)-c) ∧ Q ((z-t • domainS)-c)≤R^2) := by
  let c := nativeHoferTangentDiskCenter z R
  have hR := hℓ.trans hℓR
  have hX (x : P) : Q (x-c)=(x.1+R)^2+(x.2-z.2)^2 := by
    change (x.1-(z.1-R))^2+(x.2-z.2)^2=(x.1+R)^2+(x.2-z.2)^2
    rw [hz,zero_sub,sub_neg_eq_add]
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rw [hX] at hx
    have hle : |x.1+R|≤R := (sq_le_sq₀ (abs_nonneg _) hR.le).mp (by
      rw [sq_abs]
      linarith [sq_nonneg (x.2-z.2)])
    change x.1≤0
    linarith [le_trans (le_abs_self (x.1+R)) hle]
  · intro x hx
    rw [hX] at hx
    have hlt : |x.1+R|<R := (sq_lt_sq₀ (abs_nonneg _) hR.le).mp (by
      rw [sq_abs]
      linarith [sq_nonneg (x.2-z.2)])
    change x.1<0
    linarith [lt_of_le_of_lt (le_abs_self (x.1+R)) hlt]
  · change Q (z-c)=R^2
    rw [hX,hz,zero_add,sub_self,zero_pow (by decide : 2≠0),add_zero]
  · intro t ht
    have he : Q ((z-t • domainS)-c)=(R-t)^2 := by
      rw [hX]
      simp [domainS,smul_eq_mul,hz]
      ring
    rw [he]
    refine ⟨(sq_le_sq₀ hℓ.le (by linarith [ht.2])).mpr (by linarith [ht.2]),?_⟩
    exact (sq_le_sq₀ (by linarith [ht.2]) hR.le).mpr (by linarith [ht.1])

theorem native_hofer_true_tangent_log_annulus_outward (w : P→ℝ) (z : P) (hz : z.1=0)
    (R ℓ m : ℝ) (hℓ : 0<ℓ) (hℓR : ℓ<R) (hm : 0<m) (F : P→L[ℝ]ℝ)
    (hCont : ContinuousOn w nativeHoferCRClosedLeft) (hS : ContDiffOn ℝ ∞ w nativeHoferCROpenLeft)
    (hW : ∀ x∈nativeHoferCRClosedLeft,0≤w x)
    (hLap : ∀ x∈nativeHoferCROpenLeft,nativeCylinderLaplacian w x≤0)
    (hInner : ∀ x∈nativeHoferTrueInnerRing z R ℓ,m≤w x)
    (hzW : w z=0) (hzD : HasFDerivAt w F z) :
    0<2*(m/nativeHoferRoundLogWidth R ℓ)/R ∧
    2*(m/nativeHoferRoundLogWidth R ℓ)/R≤ -(F domainS) := by
  let c := nativeHoferTangentDiskCenter z R
  let q := fun x=>Q (x-c)
  let U := {x : P|ℓ^2<q x ∧ q x<R^2}
  let A := {x : P|ℓ^2≤q x ∧ q x≤R^2}
  let D := nativeHoferRoundLogWidth R ℓ
  let k := m/D
  let B := nativeHoferRoundLogBarrier c R ℓ m
  let G := fun x=>1*B x+(-1)*w x+0
  have hR := hℓ.trans hℓR
  have hD : 0<D := native_hofer_round_log_width_pos R ℓ hℓ hℓR
  have hk : 0<k := div_pos hm hD
  have hi : 0<ℓ^2 := sq_pos_of_pos hℓ
  have hQ := (native_hofer_translated_radius_sq_smooth c).continuous
  have hU : IsOpen U := (isOpen_lt continuous_const hQ).inter (isOpen_lt hQ continuous_const)
  have hUA : U⊆A := fun _ hx=>⟨hx.1.le,hx.2.le⟩
  obtain ⟨hC,hL,hzB,hRay⟩ := native_hofer_true_tangent_disk_geometry z hz hℓ hℓR
  have hAL : A⊆nativeHoferCRClosedLeft := fun x hx=>hC x hx.2
  have hUL : U⊆nativeHoferCROpenLeft := fun x hx=>hL x hx.2
  have hAC : IsCompact A := by
    have hDc : {x : P|q x≤R^2}=(fun y : P=>y+c) '' nativeHoferRoundClosedDisk R := by
      ext x
      constructor
      · intro hx
        exact ⟨x-c,hx,sub_add_cancel x c⟩
      · rintro ⟨v,hv,rfl⟩
        change Q (v+c-c)≤R^2
        rwa [add_sub_cancel_right]
    have hK : IsCompact {x : P|q x≤R^2} := hDc ▸
      (native_hofer_round_closed_disk_isCompact hR.le).image (continuous_id.add continuous_const)
    apply hK.of_isClosed_subset
    · exact (isClosed_le continuous_const hQ).inter (isClosed_le hQ continuous_const)
    · exact fun _ hx=>hx.2
  have hLogA : ContinuousOn (fun x=>Real.log (q x)) A :=
    (Real.contDiffOn_log (n:=∞)).continuousOn.comp hQ.continuousOn
      (fun x hx=>show q x≠0 from (hi.trans_le hx.1).ne')
  have hLogS : ContDiffOn ℝ ∞ (fun x=>Real.log (q x)) U :=
    (Real.contDiffOn_log (n:=∞)).comp (native_hofer_translated_radius_sq_smooth c).contDiffOn
      (fun x hx=>show q x≠0 from (hi.trans hx.1).ne')
  have hBC : ContinuousOn B A := (continuousOn_const.sub hLogA).const_mul k
  have hBS : ContDiffOn ℝ ∞ B U := contDiffOn_const.mul (contDiffOn_const.sub hLogS)
  have hBL (x : P) (hx : x∈U) : nativeCylinderLaplacian B x=0 := by
    let f := fun x=>Real.log (q x)
    have e : B=(fun x=> (-k)*f x+0*f x+k*Real.log (R^2)) := by
      funext x
      change k*(Real.log (R^2)-f x)=_
      ring
    rw [e,native_hofer_actual_laplacian_linear f f (-k) 0 _ hU hLogS hLogS x hx,
      native_hofer_translated_log_sq_laplacian_zero c x (hi.trans hx.1)]
    ring
  have hGC : ContinuousOn G A :=
    ((hBC.const_mul 1).add ((hCont.mono hAL).const_mul (-1))).add continuousOn_const
  have hGS : ContDiffOn ℝ ∞ G U :=
    ((contDiffOn_const.mul hBS).add (contDiffOn_const.mul (hS.mono hUL))).add contDiffOn_const
  have hGL (x : P) (hx : x∈U) : 0≤nativeCylinderLaplacian G x := by
    rw [native_hofer_actual_laplacian_linear B w 1 (-1) 0 hU hBS (hS.mono hUL) x hx,hBL x hx]
    linarith [hLap x (hUL hx)]
  have hEnds (x : P) (hx : x∈A) (hn : x∉U) : G x≤0 := by
    have hEnd : q x=ℓ^2 ∨ q x=R^2 := by
      rcases lt_or_eq_of_le hx.1 with hi'|hi'
      · rcases lt_or_eq_of_le hx.2 with ho|ho
        · exact False.elim (hn ⟨hi',ho⟩)
        · exact Or.inr ho
      · exact Or.inl hi'.symm
    have hcomp : B x≤w x := by
      rcases hEnd with hin|hout
      · change k*(Real.log (R^2)-Real.log (q x))≤w x
        rw [hin,←show D=Real.log (R^2)-Real.log (ℓ^2) from rfl]
        exact (div_mul_cancel₀ m hD.ne').le.trans (hInner x hin)
      · change k*(Real.log (R^2)-Real.log (q x))≤w x
        rw [hout,sub_self,mul_zero]
        exact hW x (hAL hx)
    change 1*B x+(-1)*w x+0≤0
    linarith
  have hCompare (x : P) (hx : x∈A) : B x≤w x := by
    have h := native_hofer_compact_planar_weak_maximum G c (R^2) (sq_nonneg R) hAC hU hUA
      (fun x hx=>hx.2) hGC hGS hGL hEnds x hx
    change 1*B x+(-1)*w x+0≤0 at h
    linarith
  let γ := fun t : ℝ=>z-t • domainS
  have hγ₀ : γ 0=z := by simp [γ]
  have hγ : HasDerivAt γ (-domainS) 0 := by
    have h := HasDerivAt.const_sub z ((hasDerivAt_id (0:ℝ)).smul_const domainS)
    simpa only [γ,id_eq,one_smul] using h
  have hzq : q z=R^2 := hzB
  have hzB' : B z=0 := by change k*(Real.log (R^2)-Real.log (q z))=0; rw [hzq,sub_self,mul_zero]
  have hEqR : Q (z-c)=R^2 := hzB
  have hPos : 0<Q (z-c) := hEqR.symm ▸ sq_pos_of_pos hR
  have hqD := native_hofer_translated_log_sq_derivative c z hPos
  have hQaxis : (fderiv ℝ (fun x=>Real.log (q x)) z) (-domainS)= -(2/R) := by
    change fderiv ℝ (fun x=>Real.log (Q (x-c))) z (-domainS)=_
    rw [hqD.fderiv,hEqR]
    simp [domainS,c,nativeHoferTangentDiskCenter,hz,smul_eq_mul]
    field_simp [hR.ne']
  have hwD : HasDerivAt (w∘γ) (-(F domainS)) 0 := by
    have h := (hγ₀.symm ▸ hzD).comp_hasDerivAt 0 hγ
    simpa only [map_neg] using h
  have hLogD : HasDerivAt ((fun x=>Real.log (q x))∘γ) (-(2/R)) 0 := by
    have hd : HasFDerivAt (fun x=>Real.log (q x)) (fderiv ℝ (fun x=>Real.log (q x)) z) (γ 0) :=
      hγ₀.symm ▸ (hqD.differentiableAt.hasFDerivAt)
    rw [←hQaxis]
    exact hd.comp_hasDerivAt 0 hγ
  have hBD : HasDerivAt (B∘γ) (2*k/R) 0 := by
    have hp := ((hasDerivAt_const (0:ℝ) (Real.log (R^2))).sub hLogD).const_mul k
    have e : k*(0- -(2/R))=2*k/R := by ring
    exact e ▸ hp
  have hBl : Tendsto (fun t : ℝ=>t⁻¹*B (γ t)) (𝓝[>]0) (𝓝 (2*k/R)) := by
    simpa only [zero_add,comp_apply,hγ₀,hzB',sub_zero,smul_eq_mul] using hBD.tendsto_slope_zero_right
  have hWl : Tendsto (fun t : ℝ=>t⁻¹*w (γ t)) (𝓝[>]0) (𝓝 (-(F domainS))) := by
    simpa only [zero_add,comp_apply,hγ₀,hzW,sub_zero,smul_eq_mul] using hwD.tendsto_slope_zero_right
  refine ⟨div_pos (mul_pos (by norm_num) hk) hR,le_of_tendsto_of_tendsto hBl hWl ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hℓR)] with t ht
  exact mul_le_mul_of_nonneg_left (hCompare (γ t) (hRay t ht)) (inv_pos.mpr ht.1).le

#print axioms native_hofer_translated_log_sq_laplacian_zero
#print axioms native_hofer_true_tangent_disk_geometry
#print axioms native_hofer_true_tangent_log_annulus_outward
end CannasHarness.Smooth.Ch11HoferNativeBoundary
