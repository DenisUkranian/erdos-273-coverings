import Grid
namespace EP273
set_option maxHeartbeats 3000000
structure Law where
  p : Nat
  q : Nat
  u : Nat
  v : Nat
  same : Nat
  other : Nat

def law : Bool → Bool → Bool → Law
  | false,false,false => ⟨504,288,168,120,1344,504⟩
  | false,false,true  => ⟨672,343,175,119,1302,672⟩
  | false,true,false  => ⟨630,320,224,128,1216,630⟩
  | false,true,true   => ⟨840,288,196,120,1072,840⟩
  | true,false,false  => ⟨840,350,252,126,840,1134⟩
  | true,false,true   => ⟨630,400,288,144,630,1296⟩
  | true,true,false   => ⟨714,364,196,140,672,1344⟩
  | true,true,true    => ⟨696,416,224,160,504,1536⟩

theorem table : ∀ a b c s i j k l : Bool,
    let w := law a b c
    (if s then w.same else w.other) ≤
    2 * rect (s == a) (s == b) (s == c) i j k l +
      w.p * bit i + w.q * bit j + w.u * bit k + w.v * bit l := by decide +kernel

theorem payoff : ∀ a b c : Bool,
    let w := law a b c
    3020 + w.p + w.q + w.u + w.v ≤ 2*w.same + 3*w.other := by decide +kernel

def key (a : RS) := law (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2) (flag (a 6) (a 16) 2)
theorem eqbit (x y z : Nat) : ((flag x y 2 == flag y z 2)) = flag x z 2 := by
  unfold flag
  have e : ∀ a b c : Fin 2, ((decide (a.val = b.val)) == (decide (b.val = c.val))) = decide (a.val = c.val) := by decide +kernel
  exact e ⟨x%2, by omega⟩ ⟨y%2, by omega⟩ ⟨z%2, by omega⟩

def row (a : RS) (r : Nat) :=
  if flag r (a 6) 6 then 0 else
  if flag r (a 6) 2 then (key a).same else (key a).other

theorem budget (a : RS) (r : Nat) (hr : r<6) :
    row a r ≤ 2*(cell a r).length +
      (key a).p * bit (flag r (a 12) 6) + (key a).q * bit (flag r (a 18) 6) +
      (key a).u * bit (flag r (a 30) 6) + (key a).v * bit (flag r (a 42) 6) := by
  unfold row
  cases h : flag r (a 6) 6 with
  | true => simp
  | false =>
    have t := table (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2) (flag (a 6) (a 16) 2)
      (flag r (a 6) 2) (flag r (a 12) 6) (flag r (a 18) 6) (flag r (a 30) 6) (flag r (a 42) 6)
    simp only [eqbit] at t
    have h1 := region a hr h
    simp only [Bool.false_eq_true, if_false]
    unfold key
    omega
end EP273
