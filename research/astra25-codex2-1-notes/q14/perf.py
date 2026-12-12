s=open('explore.cpp').read().replace('int *hi=', 'int *fr=(int*)calloc(M,sizeof(int));int *hi=').replace('int b=0;', 'int b=fr[i]>fr[j]?fr[i]:fr[j];').replace('if(k>c)', 'if(k>c)').replace('degree[i]++;degree[j]++;maxj=j;', '''degree[i]++;degree[j]++;maxj=j;
   while(fr[i]<W-1 && row[fr[i]]==~word(0))fr[i]++;
   while(fr[j]<W-1 && col[fr[j]]==~word(0))fr[j]++;''')
s=s.replace('if(tab)fprintf(tab,"%d %d %d\\n",i,j,k);','''if(tab && (i%31==0||j%31==0))fprintf(tab,"%d %d %d\\n",i,j,k);''')
open('exfast.cpp','w').write(s)
