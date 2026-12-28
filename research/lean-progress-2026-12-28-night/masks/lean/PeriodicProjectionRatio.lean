import RootProjectionCRT
import FiniteFiberCounts
namespace EP273.PeriodicProjectionRatio
open EP273.RootProjectionCRT EP273.FiniteFiberCounts EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0
def live (L:Nat) (f:Nat→Bool) (x:Nat) : Bool := f (x%L)
def classCount (P L d r : Nat) (f:Nat→Bool) : Nat :=
  count (List.range P) (fun x=>decide (x%d=r)&&live L f x)
theorem class_count (P L d r:Nat) (hL:0<L) (hd:0<d) (hr:r<d)
    (hP:L.lcm d∣P) (f:Nat→Bool) :
    classCount P L d r f=count (List.range L) (fun x=>decide (x%(L.gcd d)=r%(L.gcd d))&&f x)*(P/(L.lcm d)) := by
  let p:=L.lcm d
  have hp:0<p:=by
    by_cases hp0:p=0
    · have e:=Nat.gcd_mul_lcm L d
      change L.gcd d*p=L*d at e
      rw [hp0,Nat.mul_zero] at e
      have hprod:=Nat.mul_pos hL hd
      omega
    · omega
  obtain ⟨k,hk⟩:=hP
  let a:=fun x=>decide (x%d=r)&&f (x%L)
  have ha:∀x,a (p+x)=a x:=by
    intro x
    have hpd:d∣p:=Nat.dvd_lcm_right L d
    have hpL:L∣p:=Nat.dvd_lcm_left L d
    dsimp [a]
    rw [Nat.add_comm p x,Nat.add_mod,Nat.mod_eq_zero_of_dvd hpd,Nat.add_zero,Nat.mod_mod,
      Nat.add_mod,Nat.mod_eq_zero_of_dvd hpL,Nat.add_zero,Nat.mod_mod]
  change ((List.range P).filter a).length = _
  rw [hk,repeat_filter p k a ha]
  have hclass:((List.range p).filter a).length=(projectedLive L d r f).length :=
    exact_projected_class_count L d r hL hd hr f
  rw [hclass,Nat.mul_div_cancel_left k hp,Nat.mul_comm]
  rfl
theorem projection_gcd (L m d:Nat) (hd:d∣m) (hg:m.gcd (d.lcm L)=d) : L.gcd m=L.gcd d := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left L m)
    rw [←hg]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right L m) (Nat.dvd_trans (Nat.gcd_dvd_left L m) (Nat.dvd_lcm_right d L))
  · exact Nat.gcd_dvd_gcd_of_dvd_right L hd
theorem projection_ratio (P L m d r:Nat) (f:Nat→Bool) (hL:0<L) (hm:0<m) (hd:0<d) (hr:r<m)
    (hdm:d∣m) (hg:m.gcd (d.lcm L)=d) (hP:L.lcm m∣P) :
    m*classCount P L m r f=d*classCount P L d (r%d) f := by
  have he:=projection_gcd L m d hdm hg
  have hPd:L.lcm d∣P:=Nat.lcm_dvd
    (Nat.dvd_trans (Nat.dvd_lcm_left L m) hP)
    (Nat.dvd_trans hdm (Nat.dvd_trans (Nat.dvd_lcm_right L m) hP))
  rw [class_count P L m r hL hm hr hP f,class_count P L d (r%d) hL hd (Nat.mod_lt _ hd) hPd f,
    he,Nat.mod_mod_of_dvd r (Nat.gcd_dvd_right L d)]
  let a:=P/(L.lcm m);let b:=P/(L.lcm d);let g:=L.gcd d
  have hma:L.lcm m*a=P:=Nat.mul_div_cancel' hP
  have hdb:L.lcm d*b=P:=Nat.mul_div_cancel' hPd
  have em:=Nat.gcd_mul_lcm L m
  rw [he] at em
  have ed:=Nat.gcd_mul_lcm L d
  have e:m*a=d*b:=by
    apply Nat.eq_of_mul_eq_mul_left hL
    calc
      L*(m*a)=(L*m)*a:=by ac_rfl
      _=g*(L.lcm m*a):=by rw [←em];simp [g,Nat.mul_assoc]
      _=g*P:=by rw [hma]
      _=g*(L.lcm d*b):=by rw [hdb]
      _=(L*d)*b:=by rw [←ed];simp [g,Nat.mul_assoc]
      _=L*(d*b):=by ac_rfl
  let c:=count (List.range L) (fun x=>decide (x%g=r%g)&&f x)
  change m*(c*a)=d*(c*b)
  calc
    _=c*(m*a):=by ac_rfl
    _=c*(d*b):=by rw [e]
    _=_:=by ac_rfl
theorem weighted_projection (P L m d r T w:Nat) (f:Nat→Bool) (hL:0<L) (hm:0<m) (hd:0<d) (hr:r<m)
    (hdm:d∣m) (hg:m.gcd (d.lcm L)=d) (hP:L.lcm m∣P) (hw:T*d≤w*m) :
    T*classCount P L m r f≤w*classCount P L d (r%d) f := by
  have he:=projection_ratio P L m d r f hL hm hd hr hdm hg hP
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m*(T*classCount P L m r f)=T*(m*classCount P L m r f):=by ac_rfl
    _=T*(d*classCount P L d (r%d) f):=by rw [he]
    _=(T*d)*classCount P L d (r%d) f:=by ac_rfl
    _≤(w*m)*classCount P L d (r%d) f:=Nat.mul_le_mul_right _ hw
    _=m*(w*classCount P L d (r%d) f):=by ac_rfl
end EP273.PeriodicProjectionRatio
#print axioms EP273.PeriodicProjectionRatio.class_count
#print axioms EP273.PeriodicProjectionRatio.weighted_projection
