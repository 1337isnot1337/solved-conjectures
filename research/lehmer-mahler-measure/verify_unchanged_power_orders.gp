\\ Proof checks for integer power and trace orders at all indicated divisors.
\\ Run with gp -fq verify_unchanged_power_orders.gp.
require_value(ok, message) = if(!ok, error(message));

check_parameter(D) = {
  my(S=x^(2*D)-x^(D+1)-x^D-x^(D-1)+1, unitpoly=polcyclo(6));
  my(H=S\unitpoly, polys=factor(H)[,1], positive, P, a, t, Q, pm, qm);
  my(discP, discQ, trace_checks=0, full_checks=0, period_checks=0);
  require_value(S==H*unitpoly, "inexact removal of the sixth cyclotomic polynomial");
  require_value((H+x^(D-1))%(x^D-1)==0, "cyclic ring remainder");
  positive=select(f -> polsturm(f,[1,+oo])>0, polys);
  require_value(#positive==1, "unique exterior positive factor");
  P=positive[1]; a=Mod(x,P); t=a+1/a;
  Q=minpoly(t); discP=poldisc(P); discQ=poldisc(Q);
  require_value(poldegree(P)==2*poldegree(Q), "reciprocal extension degree");
  require_value(abs(polresultant(Q,x^2-4))==1, "finite relative discriminant");
  foreach(divisors(D),m,
    require_value(abs(polresultant(P,x^m-1))==1, "ordinary periodic norm");
    period_checks++;
    qm=minpoly(a^m+a^(-m));
    require_value(poldegree(qm)==poldegree(Q) && poldisc(qm)==discQ, "trace order");
    trace_checks++;
    if(D%(2*m)==0,
      require_value(abs(polresultant(P,x^m+1))==1, "sign-reversing periodic norm");
      period_checks++;
      pm=charpoly(a^m);
      require_value(poldisc(pm)==discP, "full order");
      full_checks++;
    );
  );
  [trace_checks,full_checks,period_checks];
};

run() = {
  my(parameters=[6,12,18,24,30,36,42,60], total=[0,0,0]);
  foreach(parameters,D,total+=check_parameter(D));
  print(#parameters, " composite parameters, ",total[1], " trace orders, ",
        total[2], " full orders and ",total[3], " periodic norm checks passed.");
};
run();
