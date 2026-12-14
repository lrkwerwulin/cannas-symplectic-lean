import CannasHarness.Chapter11HoferNativeTrueTangentAnnulus
import CannasHarness.Chapter11HoferNativeMovingExteriorPeakBounds

/-! A weak-to-strong maximum argument using the resident real
nonsingular logarithmic barrier. No official harmonic-analysis
cache or complex-circle theorem is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
noncomputable section
open Set Filter Function Metric Topology
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "Q" => nativeHoferRadiusSq
local notation "rad" => nativeHoferEuclideanRadius

theorem native_hofer_actual_planar_log_annulus_comparison
    (w : P→ℝ) {O : Set P} (_hO : IsOpen O) (hS : ContDiffOn ℝ ∞ w O)
    (hW : ∀ x∈O,0≤w x) (hLap : ∀ x∈O,nativeCylinderLaplacian w x≤0)
    (c : P) (R ℓ m : ℝ) (hℓ : 0<ℓ) (hℓR : ℓ<R) (hm : 0<m)
    (hDisk : ∀ x : P,Q (x-c)≤R^2→x∈O)
    (hInner : ∀ x : P,Q (x-c)=ℓ^2→m≤w x) :
    ∀ x : P,ℓ^2≤Q (x-c) ∧ Q (x-c)≤R^2→nativeHoferRoundLogBarrier c R ℓ m x≤w x := by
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
  have hAL : A⊆O := fun x hx=>hDisk x hx.2
  have hUL : U⊆O := hUA.trans hAL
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
    ((hBC.const_mul 1).add ((hS.continuousOn.mono hAL).const_mul (-1))).add continuousOn_const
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
  exact hCompare

theorem native_hofer_nonnegative_planar_superharmonic_interior_zero_is_constant
    (w : P→ℝ) {O : Set P} (hO : IsOpen O) (hConn : IsPreconnected O)
    (hSmooth : ContDiffOn ℝ ∞ w O) (hNon : ∀ x∈O,0≤w x)
    (hLap : ∀ x∈O,nativeCylinderLaplacian w x≤0)
    (a : P) (ha : a∈O) (hZero : w a=0) :
    ∀ x∈O,w x=0 := by
  let V := O∩w⁻¹' Ioi (0:ℝ)
  have hV : IsOpen V := hSmooth.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  have hMetric (z : P) : ‖z‖≤rad z ∧ rad z≤2*‖z‖ := by
    simpa only [nativeHoferEuclideanRadius,dist_zero_right,map_zero,sub_zero] using
      native_hofer_original_product_and_complex_chord_bounds z (0:P)
  have hSq (z : P) : Q z=(rad z)^2 := native_round_radius_sq_of_prod z
  have hCl : closure V∩O⊆V := by
    intro x hx
    obtain ⟨δ,hδ,hD⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx.2)
    obtain ⟨p,hp,hpx⟩ := Metric.mem_closure_iff.mp hx.1 (δ/8) (by positivity)
    by_cases hxEq : x=p
    · exact hxEq.symm ▸ hp
    let R := δ/2
    let r₀ := rad (x-p)
    have hR : 0<R := half_pos hδ
    have hxP : ‖x-p‖<δ/8 := by simpa only [dist_eq_norm] using hpx
    have hRP : r₀<R := (hMetric (x-p)).2.trans_lt (by dsimp [R]; linarith only [hδ,hxP])
    have hRp : 0<r₀ := (norm_pos_iff.mpr (sub_ne_zero.mpr hxEq)).trans_le (hMetric _).1
    have hDisk (y : P) (hy : Q (y-p)≤R^2) : y∈O := by
      have hrad : rad (y-p)≤R := (sq_le_sq₀ (norm_nonneg _) hR.le).mp (hSq _ ▸ hy)
      have hDist : dist y p≤R := by
        rw [dist_eq_norm]
        exact ((hMetric (y-p)).1).trans hrad
      have hδz : dist y x<δ := by
        have he := dist_triangle y p x
        rw [dist_comm p x] at he
        dsimp [R] at hDist
        linarith only [he,hDist,hpx,hδ]
      exact hD (mem_ball.mpr hδz)
    have hpO : p∈O := hp.1
    have hpw : 0<w p := hp.2
    let m := w p/2
    have hm : 0<m := half_pos hpw
    have hmL : m<w p := half_lt_self hpw
    have hP := (hSmooth.continuousOn p hpO).continuousAt (hO.mem_nhds hpO)
    obtain ⟨e,he,hE⟩ := Metric.mem_nhds_iff.mp (hP.preimage_mem_nhds (Ioi_mem_nhds hmL))
    let ℓ := min R (min r₀ e)/2
    have hMin : 0<min R (min r₀ e) := lt_min hR (lt_min hRp he)
    have hℓ : 0<ℓ := half_pos hMin
    have hℓR : ℓ<R := (half_lt_self hMin).trans_le (min_le_left _ _)
    have hℓr : ℓ<r₀ := (half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hℓe : ℓ<e := (half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hInner (y : P) (hy : Q (y-p)=ℓ^2) : m≤w y := by
      have hrad : rad (y-p)=ℓ := (sq_eq_sq₀ (norm_nonneg _) hℓ.le).mp
        ((hSq (y-p)).symm.trans hy)
      have hdist : dist y p<e := by
        rw [dist_eq_norm]
        exact ((hMetric (y-p)).1.trans_eq hrad).trans_lt hℓe
      exact (show m<w y from hE (mem_ball.mpr hdist)).le
    have hXQ : ℓ^2≤Q (x-p) ∧ Q (x-p)≤R^2 := by
      rw [hSq]
      exact ⟨(sq_le_sq₀ hℓ.le hRp.le).mpr hℓr.le,(sq_le_sq₀ hRp.le hR.le).mpr hRP.le⟩
    have hC := native_hofer_actual_planar_log_annulus_comparison
      w hO hSmooth hNon hLap p R ℓ m hℓ hℓR hm hDisk hInner x hXQ
    have hLog : 0<Real.log (R^2)-Real.log (Q (x-p)) := by
      rw [hSq]
      exact sub_pos.mpr (Real.log_lt_log (sq_pos_of_pos hRp) ((sq_lt_sq₀ hRp.le hR.le).mpr hRP))
    have hB : 0<nativeHoferRoundLogBarrier p R ℓ m x :=
      mul_pos (div_pos hm (native_hofer_round_log_width_pos R ℓ hℓ hℓR)) hLog
    exact ⟨hx.2,hB.trans_le hC⟩
  intro x hx
  by_contra h
  have hp : 0<w x := lt_of_le_of_ne (hNon x hx) (Ne.symm h)
  have hAll : O⊆V := hConn.subset_of_closure_inter_subset hV ⟨x,hx,⟨hx,hp⟩⟩ hCl
  exact (show 0<w a from (hAll ha).2).ne' hZero

#print axioms native_hofer_actual_planar_log_annulus_comparison
#print axioms native_hofer_nonnegative_planar_superharmonic_interior_zero_is_constant
end CannasHarness.Smooth.Ch11HoferNativeBoundary
