Theory distributedSystems
Ancestors arithmetic list relation

(* INTRODUCTION
This is my own replication of the Marin Kleppmann's example of proving the 
[Correctness proofs of distributed systems with Isabelle/HOL](https://www.youtube.com/watch?v=Uav5jWHNghY). 
The tutorial is also viewable in text form on his blog [here](https://martin.kleppmann.com/2022/10/12/verifying-distributed-systems-isabelle.html). 

The techniques are quite simple. We define a distributed system as a list of principles. The principles may 
receive user input, messages from other principles, and timeouts. A principle can also send messages to other 
principles. The network is unordered and may duplicate and drop messages. Time is modelled in a discrete fashion. 
Where at each timestep one principle can receive something and optionally send something. 

The tutorial only models safety but not progress so we don't need to reason around fairness and only reason that
some dangerous state is unreachable. 
*)

(* DEFINING THE MODEL 
In this section, we define the state of the distributed system, the individual the individual principle's state function, 
and the notion of a valid execution of the distributed system. 

In this distributed system, we'll model it as a fixed set of principles. This is analogous to when a company has a 
set amount of servers and we're only proving that the algorithm is safe till the next infrastructure change. The distributed
system we'll be parametric on the number of principles, and the state of the distributed system will be a list of principle states
with the length of the list equal to the number of principles. 

A principal's step function takes in the ID of the principal, its current state, and an event
(user request, message, or timeout). It returns the next state and a list of outgoing messages.
The local algorithm is deterministic and always returns an outcome. Ignoring an event can be
modelled by returning the unchanged state and an empty message list. 
*)

(* A system state contains one local state per principal. *)
Type system_state = ``:'s list``;

Definition valid_system_state_def:
  valid_system_state n (states : 's system_state) <=>
    LENGTH states = n
End

Datatype:
  event = Request 'req | Receive num 'msg | Timeout
End

(* Arguments: principal ID, current state, event.
   Result: next state and outgoing messages.
   Each outgoing message is a (recipient ID, payload) pair. *)
Type local_step =
  ``:num -> 's -> 'event -> ('s # (num # 'msg) list)``;

(* History entries are (sender ID, recipient ID, payload).
   The history is retained, allowing repeated delivery. *)
Definition system_step_def:
  system_step n step states sent states' sent' <=>
    valid_system_state n states /\
    ?i ev next outgoing.
      i < n /\
      (case ev of
         Request request => T
       | Receive sender msg => MEM (sender, i, msg) sent
       | Timeout => T) /\
      step i (EL i states) ev = (next, outgoing) /\
      states' = LUPDATE next i states /\
      sent' = sent ++ MAP (\(recipient, msg). (i, recipient, msg)) outgoing
End

(*
Let's use these definitions to model a simple centralised acceptor algorithm. 

Principle 0 will be the acceptor.
Principles 1 - n are proposers. 

When a proposer receives a user message, it will propose that value to the acceptor. 
If this is the first proposal the acceptor has seen, it will accept that value and respond
with 'Accept value‘. Otherwise, if the acceptor has already accepted another value it will
instead respond with ‘Accept other_value’. 
When the proposer receives an ‘Accept value’ message, it will change it's state to ‘Accept value’. 

The safety property of this algorithm is that no two principles will accept different values. 
*)

Datatype:
  consensus_state = Null | Accepted 'value
End

Datatype:
  consensus_message = Propose 'value | Accept 'value
End

(* Keep the first proposed value, and reply with the stored value. *)
Definition acceptor_step_def:
  acceptor_step state ev =
    case ev of
      Receive sender (Propose value) =>
        (case state of
           Null => (Accepted value, [(sender, Accept value)])
         | Accepted stored => (state, [(sender, Accept stored)]))
    | _ => (state, [])
End

(* Requests go to node 0; acceptance messages record the chosen value. *)
Definition proposer_step_def:
  proposer_step state ev =
    case ev of
      Request value => (state, [(0, Propose value)])
    | Receive sender (Accept value) => (Accepted value, [])
    | _ => (state, [])
End

Definition consensus_step_def:
  consensus_step id state ev =
    if id = 0 then acceptor_step state ev
    else proposer_step state ev
End

(* RTC is reflexive-transitive closure: zero or more system steps. *)
Definition consensus_reachable_def:
  consensus_reachable n states sent <=>
    RTC (\(before, history) (after, history').
           system_step n consensus_step before history after history')
        (REPLICATE n Null, []) (states, sent)
End

(* INVARIANT
   A configuration consists of the local states and the message history.
   Replies justify accepted values, agree with node 0, and originate there. *)
Definition consensus_inv_def:
  consensus_inv (states, sent) <=>
    (!v. MEM (Accepted v) states ==>
         ?recipient. MEM (0, recipient, Accept v) sent) /\
    (!v recipient. MEM (0, recipient, Accept v) sent ==>
                   EL 0 states = Accepted v) /\
    (!sender recipient v. MEM (sender, recipient, Accept v) sent ==>
                          sender = 0)
End

Theorem consensus_inv_initial:
  consensus_inv (REPLICATE n Null, [])
Proof
  simp[consensus_inv_def]
QED

(* THREE ACTIONS THAT PRESERVE THE INVARIANT *)

(* A proposal adds no Accept messages and changes no accepted states. *)
Theorem consensus_inv_proposal[simp]:
  consensus_inv (states, sent ++ [(sender, recipient, Propose value)]) <=>
  consensus_inv (states, sent)
Proof
  simp[consensus_inv_def]
QED

(* The acceptor either chooses its first value or reaffirms its old one. *)
Theorem consensus_inv_send_reply:
  consensus_inv (states, sent) /\ 0 < LENGTH states /\
  (EL 0 states = Null \/ EL 0 states = Accepted value) ==>
  consensus_inv (LUPDATE (Accepted value) 0 states,
                 sent ++ [(0, recipient, Accept value)])
Proof
  Cases_on `states` >> simp[] >>
  Cases_on `h` >>
  gvs[consensus_inv_def, LUPDATE_def] >>
  metis_tac[]
QED

(* A proposer records a reply that already appears in the history. *)
Theorem consensus_inv_receive_reply:
  consensus_inv (states, sent) /\ i <> 0 /\
  MEM (sender, i, Accept value) sent ==>
  consensus_inv (LUPDATE (Accepted value) i states, sent)
Proof
  simp[consensus_inv_def] >> rpt strip_tac
  >- (imp_res_tac MEM_LUPDATE_E >> fs[] >> metis_tac[])
  >- (metis_tac[EL_LUPDATE, EL])
  >- (metis_tac[])
QED

(* ONE STEP: compute the local action, then use the corresponding lemma.
   AllCaseEqs expands the remaining message/state case expressions. *)
Theorem consensus_inv_step:
  consensus_inv (states, sent) /\
  system_step n consensus_step states sent states' sent' ==>
  consensus_inv (states', sent')
Proof
  rw[system_step_def] >>
  Cases_on `i = 0` >> Cases_on `ev` >>
  gvs[consensus_step_def, acceptor_step_def, proposer_step_def, AllCaseEqs()] >>
  metis_tac[consensus_inv_send_reply, consensus_inv_receive_reply,
            LUPDATE_SAME, EL, valid_system_state_def]
QED

(* REACHABILITY: prove the invariant initially and preserve it at each step.
   Generalizing the pair lets RTC induction treat it as one configuration. *)
Theorem consensus_invariant:
  !n states sent.
    consensus_reachable n states sent ==> consensus_inv (states, sent)
Proof
  gen_tac >> rewrite_tac[consensus_reachable_def] >>
  map_every qx_gen_tac [`states`, `sent`] >>
  qspec_tac (`(states, sent)`, `config`) >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >>
  simp[pairTheory.FORALL_PROD, consensus_inv_initial] >>
  metis_tac[consensus_inv_step]
QED

Theorem consensus_safety:
  !n states sent v w.
    consensus_reachable n states sent /\
    MEM (Accepted v) states /\
    MEM (Accepted w) states ==>
    v = w
Proof
  rpt strip_tac >>
  (* Both accepted values agree with the acceptor's state. *)
  `Accepted v = Accepted w`
    by metis_tac[consensus_invariant, consensus_inv_def] >>
  fs[]
QED
